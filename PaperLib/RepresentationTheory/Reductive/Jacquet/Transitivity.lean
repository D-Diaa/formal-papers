module

public import PaperLib.RepresentationTheory.Reductive.Cuspidal
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic

/-!
# Transitivity of Jacquet Restriction and Non-Vacuity Witnesses

This module establishes transitivity of normalized Jacquet restriction along nested parabolic
subgroups `Q ≤ P ≤ G` and provides domain-authentic `[Nontrivial]` witnesses for
`Representation.IsSupercuspidalAlong`:

* **Nested normalizing character**: given `Q ≤ P ≤ G`, `π : P →* L`, a surjective projection
  `ψ : (Q.subgroupOf P).map π →* M`, and characters `δP : L →* kˣ`, `δQbar : M →* kˣ` with `δP`
  trivial on `ψ.ker`, `Representation.nestedParabolicChar` constructs the unique character
  `δQ : M →* kˣ` satisfying `δQ (Subgroup.nestedLeviProj hQP π ψ q) = δP (π q) * δQbar (...)`
  (`Representation.existsUnique_nestedParabolicChar`).
* **Jacquet transitivity**: when `π.ker ≤ Q` and `δP` vanishes on `ψ.ker`,
  `Representation.jacquetTransitivityEquiv` constructs the canonical `M`-equivariant `k`-linear
  isomorphism `r_{Q̄, δ_{Q̄}}(r_{P, δ_P}(V)) ≃ r_{Q, δ_Q}(V)`.
* **Non-vacuity witnesses**: `Representation.exists_nontrivial_isSupercuspidalAlong` and
  `Representation.exists_nontrivial_not_isSupercuspidalAlong` exhibit `[Nontrivial]`
  `ℚ`-representations of `Equiv.Perm (Fin 3)` that are respectively supercuspidal and
  non-supercuspidal along the sign projection with alternating unipotent kernel `A₃`.

## Main declarations

* `Representation.nestedParabolicChar`, `Representation.nestedParabolicChar_nestedLeviProj_apply`,
  `Representation.existsUnique_nestedParabolicChar`: uniquely induced normalizing character along
  `Subgroup.nestedLeviProj`.
* `Representation.jacquetTransitivityEquiv`: `M`-equivariant transitivity isomorphism
  `r_{Q̄, δ_{Q̄}}(r_{P, δ_P}(V)) ≃ r_{Q, δ_Q}(V)` along nested parabolics `Q ≤ P ≤ G`.
* `Representation.exists_nontrivial_isSupercuspidalAlong`,
  `Representation.exists_nontrivial_not_isSupercuspidalAlong`: domain-authentic `[Nontrivial]`
  positive and negative witnesses for `IsSupercuspidalAlong`.
-/

public section

namespace Representation

/-! ### Transitivity of Jacquet restriction along nested parabolics -/

section JacquetTransitivity

variable {k G L M V : Type*} [CommRing k] [Group G] [Group L] [Group M]
  [AddCommGroup V] [Module k V]

/-- The induced normalizing character `δ_Q : M →* kˣ` on a nested parabolic quotient satisfying
`δ_Q (Subgroup.nestedLeviProj hQP π ψ q) = δ_P (π q) * δ_{Q̄} (Subgroup.nestedLeviProj hQP π ψ q)`
when `δ_P` is trivial on `ψ.ker`. -/
@[expose] noncomputable def nestedParabolicChar (Q P : Subgroup G) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1) : M →* kˣ :=
  ((QuotientGroup.lift ψ.ker (δP.comp ((Q.subgroupOf P).map π).subtype)
    (fun u hu ↦ MonoidHom.mem_ker.mpr (hδP u hu))).comp
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm.toMonoidHom) * δQbar

/-- Definitional unfolding of `Representation.nestedParabolicChar`. -/
theorem nestedParabolicChar_def (Q P : Subgroup G) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1) :
    nestedParabolicChar Q P π ψ hψ δP δQbar hδP =
      ((QuotientGroup.lift ψ.ker (δP.comp ((Q.subgroupOf P).map π).subtype)
        (fun u hu ↦ MonoidHom.mem_ker.mpr (hδP u hu))).comp
          (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm.toMonoidHom) * δQbar :=
  rfl

/-- Evaluation of `Representation.nestedParabolicChar` on `ψ qbar`. -/
@[simp, grind =]
theorem nestedParabolicChar_apply (Q P : Subgroup G) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1) (qbar : (Q.subgroupOf P).map π) :
    nestedParabolicChar Q P π ψ hψ δP δQbar hδP (ψ qbar) =
      δP (qbar : L) * δQbar (ψ qbar) := by
  have hsymm :
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm (ψ qbar) = (qbar : _ ⧸ ψ.ker) := by
    apply (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  change QuotientGroup.lift ψ.ker (δP.comp ((Q.subgroupOf P).map π).subtype)
      (fun u hu ↦ MonoidHom.mem_ker.mpr (hδP u hu))
      ((QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm (ψ qbar)) *
      δQbar (ψ qbar) = δP qbar.1 * δQbar (ψ qbar)
  rw [hsymm, QuotientGroup.lift_mk']
  rfl

/-- Evaluation of `nestedParabolicChar` along the composite projection `Subgroup.nestedLeviProj`. -/
theorem nestedParabolicChar_nestedLeviProj_apply {Q P : Subgroup G} (hQP : Q ≤ P)
    (π : P →* L) (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1) (q : Q) :
    nestedParabolicChar Q P π ψ hψ δP δQbar hδP (Subgroup.nestedLeviProj hQP π ψ q) =
      δP (π ⟨q.1, hQP q.2⟩) * δQbar (Subgroup.nestedLeviProj hQP π ψ q) := by
  rw [Subgroup.nestedLeviProj_apply]
  exact nestedParabolicChar_apply Q P π ψ hψ δP δQbar hδP _

/-- Uniqueness and existence of the composite normalizing character `δ_Q : M →* kˣ`. -/
theorem existsUnique_nestedParabolicChar {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1) :
    ∃! δQ : M →* kˣ, ∀ q : Q,
      δQ (Subgroup.nestedLeviProj hQP π ψ q) =
        δP (π ⟨q.1, hQP q.2⟩) * δQbar (Subgroup.nestedLeviProj hQP π ψ q) := by
  refine ⟨nestedParabolicChar Q P π ψ hψ δP δQbar hδP,
    nestedParabolicChar_nestedLeviProj_apply hQP π ψ hψ δP δQbar hδP, fun δ' hδ' ↦ ?_⟩
  ext m
  obtain ⟨q, rfl⟩ := Subgroup.surjective_nestedLeviProj hQP π ψ hψ m
  rw [hδ' q, nestedParabolicChar_nestedLeviProj_apply]

/-- Transitivity of normalized Jacquet restriction along nested parabolic subgroups `Q ≤ P ≤ G`:
when `ker π ≤ Q` and `δ_P` vanishes on `ker ψ`, the canonical projection `V / V(N_P) → V / V(N_Q)`
descends to an `M`-equivariant `k`-linear isomorphism
`r_{Q̄, δ_{Q̄}}(r_{P, δ_P}(V)) ≃ r_{Q, δ_Q}(V)`. -/
@[expose] noncomputable def jacquetTransitivityEquiv
    {Q P : Subgroup G} (hQP : Q ≤ P)
    (π : P →* L) (hπ : Function.Surjective π)
    (hker : ∀ u ∈ π.ker, (u : G) ∈ Q)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1)
    (ρ : Representation k G V) :
    (jacquet ((Q.subgroupOf P).map π) ψ hψ δQbar (jacquet P π hπ δP ρ)).Equiv
      (jacquet Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ)
        (nestedParabolicChar Q P π ψ hψ δP δQbar hδP) ρ) := by
  let Qbar := (Q.subgroupOf P).map π
  let ψQ := Subgroup.nestedLeviProj hQP π ψ
  let hψQ := Subgroup.surjective_nestedLeviProj hQP π ψ hψ
  let δQ := nestedParabolicChar Q P π ψ hψ δP δQbar hδP
  let W₁ := jacquet P π hπ δP ρ
  have hNP_le_NQ : unipotentRad P π ≤ unipotentRad Q ψQ :=
    Subgroup.map_subtype_ker_le_ker_nestedLeviProj hQP π hker ψ
  let fwd₁ : Coinvariants (ρ.comp (unipotentRad P π).subtype) →ₗ[k]
      Coinvariants (ρ.comp (unipotentRad Q ψQ).subtype) :=
    Coinvariants.lift (ρ.comp (unipotentRad P π).subtype)
      (Coinvariants.mk (ρ.comp (unipotentRad Q ψQ).subtype)) fun n ↦
        LinearMap.ext fun v ↦
          (Coinvariants.mk_eq_iff _).mpr (sub_mem_jacquetSubmodule ρ (hNP_le_NQ n.2) v)
  let toFunLin : Coinvariants (W₁.comp (unipotentRad Qbar ψ).subtype) →ₗ[k]
      Coinvariants (ρ.comp (unipotentRad Q ψQ).subtype) :=
    Coinvariants.lift (W₁.comp (unipotentRad Qbar ψ).subtype) fwd₁ fun ubar ↦ by
      apply Coinvariants.hom_ext
      ext v
      obtain ⟨ubarP, hubar_ker⟩ := mem_unipotentRad_iff.mp ubar.2
      obtain ⟨p, hpQ_sub, hp_eq⟩ := Subgroup.mem_map.mp ubarP
      have hpQ : (p : G) ∈ Q := Subgroup.mem_subgroupOf.mp hpQ_sub
      have huNQ : (p : G) ∈ unipotentRad Q ψQ := by
        refine mem_unipotentRad_iff.mpr ⟨hpQ, ?_⟩
        rw [Subgroup.nestedLeviProj_apply]
        refine Eq.trans (congrArg ψ ?_) hubar_ker
        exact Subtype.ext hp_eq
      have hδPu : δP (π p) = 1 := by
        have hmem_ker : (⟨ubar.1, ubarP⟩ : Qbar) ∈ ψ.ker := hubar_ker
        simpa only [hp_eq] using hδP ⟨ubar.1, ubarP⟩ hmem_ker
      change fwd₁ (W₁ ubar.1 (Coinvariants.mk _ v)) = fwd₁ (Coinvariants.mk _ v)
      rw [← hp_eq, jacquet_apply_mk, hδPu, inv_one, one_smul]
      exact (Coinvariants.mk_eq_iff _).mpr (sub_mem_jacquetSubmodule ρ huNQ v)
  let invFunLin : Coinvariants (ρ.comp (unipotentRad Q ψQ).subtype) →ₗ[k]
      Coinvariants (W₁.comp (unipotentRad Qbar ψ).subtype) :=
    Coinvariants.lift (ρ.comp (unipotentRad Q ψQ).subtype)
      ((Coinvariants.mk (W₁.comp (unipotentRad Qbar ψ).subtype)).comp
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype)))
      fun u ↦ LinearMap.ext fun v ↦ by
        obtain ⟨huQ, hψQu⟩ := mem_unipotentRad_iff.mp u.2
        let p : P := ⟨u.1, hQP huQ⟩
        have hp_mem : π p ∈ Qbar :=
          Subgroup.mem_map.mpr ⟨p, Subgroup.mem_subgroupOf.mpr huQ, rfl⟩
        have hker_u : (⟨π p, hp_mem⟩ : Qbar) ∈ ψ.ker :=
          (Subgroup.mem_ker_nestedLeviProj_iff hQP π ψ ⟨u.1, huQ⟩).mp hψQu
        have hubar_mem : π p ∈ unipotentRad Qbar ψ :=
          mem_unipotentRad_iff.mpr ⟨hp_mem, hker_u⟩
        have hδPu : δP (π p) = 1 :=
          hδP ⟨π p, hp_mem⟩ hker_u
        change Coinvariants.mk (W₁.comp (unipotentRad Qbar ψ).subtype)
            (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (p : G) v)) =
          Coinvariants.mk (W₁.comp (unipotentRad Qbar ψ).subtype)
            (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v)
        have hact : Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (p : G) v) =
            W₁ (π p) (Coinvariants.mk _ v) := by
          rw [jacquet_apply_mk, hδPu, inv_one, one_smul]
        rw [hact]
        exact (Coinvariants.mk_eq_iff _).mpr
          (sub_mem_jacquetSubmodule W₁ hubar_mem (Coinvariants.mk _ v))
  let e : Coinvariants (W₁.comp (unipotentRad Qbar ψ).subtype) ≃ₗ[k]
      Coinvariants (ρ.comp (unipotentRad Q ψQ).subtype) :=
    LinearEquiv.ofLinearMap toFunLin invFunLin
      (Coinvariants.hom_ext (LinearMap.ext fun _ ↦ rfl))
      (Coinvariants.hom_ext (Coinvariants.hom_ext (LinearMap.ext fun _ ↦ rfl)))
  refine Equiv.mk e fun m ↦ ?_
  obtain ⟨q, rfl⟩ := hψQ m
  apply Coinvariants.hom_ext
  apply Coinvariants.hom_ext
  ext v
  let qbar : Qbar := ⟨π ⟨q.1, hQP q.2⟩, ⟨⟨q.1, hQP q.2⟩, q.2, rfl⟩⟩
  have hψqbar : ψ qbar = ψQ q := (Subgroup.nestedLeviProj_apply hQP π ψ q).symm
  change e (jacquet Qbar ψ hψ δQbar W₁ (ψQ q)
      (Coinvariants.mk (W₁.comp (unipotentRad Qbar ψ).subtype)
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v))) =
    jacquet Q ψQ hψQ δQ ρ (ψQ q)
      (e (Coinvariants.mk (W₁.comp (unipotentRad Qbar ψ).subtype)
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v)))
  rw [← hψqbar]
  have he_mk : ∀ x : V,
      e (Coinvariants.mk (W₁.comp (unipotentRad Qbar ψ).subtype)
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) x)) =
      Coinvariants.mk (ρ.comp (unipotentRad Q ψQ).subtype) x :=
    fun _ ↦ rfl
  have hW₁_act : W₁ (qbar : L) (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v) =
      ((δP (π ⟨q.1, hQP q.2⟩))⁻¹ : kˣ) •
        Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (q : G) v) :=
    jacquet_apply_mk P π hπ δP ρ ⟨q.1, hQP q.2⟩ v
  rw [jacquet_apply_mk, hW₁_act, Units.smul_def, Units.smul_def, map_smul, map_smul, map_smul,
    he_mk, he_mk, hψqbar, jacquet_apply_mk]
  have hchar : δQ (ψQ q) = δP (π ⟨q.1, hQP q.2⟩) * δQbar (ψQ q) :=
    nestedParabolicChar_nestedLeviProj_apply hQP π ψ hψ δP δQbar hδP q
  rw [hchar, mul_inv_rev, mul_smul, Units.smul_def, Units.smul_def]

/-- Forward action of `Representation.jacquetTransitivityEquiv` on coinvariant classes. -/
@[simp, grind =]
theorem jacquetTransitivityEquiv_apply_mk
    {Q P : Subgroup G} (hQP : Q ≤ P)
    (π : P →* L) (hπ : Function.Surjective π)
    (hker : ∀ u ∈ π.ker, (u : G) ∈ Q)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1)
    (ρ : Representation k G V) (v : V) :
    jacquetTransitivityEquiv hQP π hπ hker ψ hψ δP δQbar hδP ρ
      (Coinvariants.mk _ (Coinvariants.mk _ v)) =
      Coinvariants.mk _ v := by
  rfl

/-- Inverse action of `Representation.jacquetTransitivityEquiv` on coinvariant classes. -/
@[simp, grind =]
theorem jacquetTransitivityEquiv_symm_apply_mk
    {Q P : Subgroup G} (hQP : Q ≤ P)
    (π : P →* L) (hπ : Function.Surjective π)
    (hker : ∀ u ∈ π.ker, (u : G) ∈ Q)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (δP : L →* kˣ) (δQbar : M →* kˣ)
    (hδP : ∀ u ∈ ψ.ker, δP (u : L) = 1)
    (ρ : Representation k G V) (v : V) :
    (jacquetTransitivityEquiv hQP π hπ hker ψ hψ δP δQbar hδP ρ).symm
      (Coinvariants.mk _ v) =
      Coinvariants.mk _ (Coinvariants.mk _ v) := by
  rfl

end JacquetTransitivity

/-! ### Domain-authentic non-vacuity witnesses -/

section NonVacuityWitnesses

/-- The `2`-dimensional zero-sum hyperplane `{v : Fin 3 → ℚ | v 0 + v 1 + v 2 = 0}` inside
`Fin 3 → ℚ`, invariant under coordinate permutations by `Equiv.Perm (Fin 3)`. -/
private def permThreeZeroSumSubmodule : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 0 + v 1 + v 2 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
    linarith
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    calc
      c * a 0 + c * a 1 + c * a 2 = c * (a 0 + a 1 + a 2) := by ring
      _ = 0 := by rw [ha, mul_zero]

@[simp, grind =]
private theorem mem_permThreeZeroSumSubmodule_iff {v : Fin 3 → ℚ} :
    v ∈ permThreeZeroSumSubmodule ↔ v 0 + v 1 + v 2 = 0 :=
  Iff.rfl

private instance instNontrivialPermThreeZeroSumSubmodule :
    Nontrivial permThreeZeroSumSubmodule := by
  refine ⟨⟨![1, -1, 0], by norm_num [Fin.sum_univ_three]⟩, ⟨0, zero_mem _⟩, ?_⟩
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  norm_num at h0

/-- The standard `2`-dimensional representation of `Equiv.Perm (Fin 3)` on
`permThreeZeroSumSubmodule` acting by `g • v = v ∘ g⁻¹`. -/
private def permThreeZeroSumRep :
    Representation ℚ (Equiv.Perm (Fin 3)) permThreeZeroSumSubmodule where
  toFun g :=
    { toFun v := ⟨fun i ↦ v.1 (g⁻¹ i), by
        rw [mem_permThreeZeroSumSubmodule_iff]
        have hsum : ∑ i : Fin 3, v.1 (g⁻¹ i) = ∑ i : Fin 3, v.1 i :=
          Equiv.sum_comp g⁻¹ v.1
        have hv : ∑ i : Fin 3, v.1 i = 0 := by
          rw [Fin.sum_univ_three]
          exact v.2
        have hres := hsum.trans hv
        rwa [Fin.sum_univ_three] at hres⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (funext fun i ↦ by simp)
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ Subtype.ext (funext fun i ↦ by
    rw [mul_apply_eq_comp]
    change v.1 ((g₁ * g₂)⁻¹ i) = v.1 (g₂⁻¹ (g₁⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply])

@[simp, grind =]
private theorem coe_permThreeZeroSumRep_apply (g : Equiv.Perm (Fin 3))
    (v : permThreeZeroSumSubmodule) (i : Fin 3) :
    (permThreeZeroSumRep g v : Fin 3 → ℚ) i = v.1 (g⁻¹ i) :=
  rfl

/-- The sign homomorphism `(⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℤˣ` whose unipotent kernel is
the alternating group `A₃`. -/
private def permThreeTopSign : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℤˣ :=
  Equiv.Perm.sign.comp (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype

private theorem surjective_permThreeTopSign : Function.Surjective permThreeTopSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_top _⟩, ?_⟩
    exact Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)

/-- Positive non-vacuity witness for `IsSupercuspidalAlong`: there exist a subgroup and surjective
Levi projection on `Equiv.Perm (Fin 3)` together with a `[Nontrivial]` `ℚ`-representation that is
supercuspidal along that projection. -/
theorem exists_nontrivial_isSupercuspidalAlong :
    ∃ (P : Subgroup (Equiv.Perm (Fin 3))) (π : P →* ℤˣ) (_ : Function.Surjective π)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (ρ : Representation ℚ (Equiv.Perm (Fin 3)) V),
      ρ.IsSupercuspidalAlong P π := by
  refine ⟨⊤, permThreeTopSign, surjective_permThreeTopSign, permThreeZeroSumSubmodule,
    inferInstance, inferInstance, inferInstance, permThreeZeroSumRep, ?_⟩
  rw [isSupercuspidalAlong_iff_jacquetSubmodule_eq_top, Submodule.eq_top_iff']
  intro v
  let c : Equiv.Perm (Fin 3) := finRotate 3
  have hc : c ∈ unipotentRad ⊤ permThreeTopSign := by
    refine mem_unipotentRad_iff.mpr ⟨Subgroup.mem_top c, ?_⟩
    change Equiv.Perm.sign (finRotate 3) = 1
    decide
  have hcinv : c⁻¹ ∈ unipotentRad ⊤ permThreeTopSign :=
    (unipotentRad ⊤ permThreeTopSign).inv_mem hc
  have hmem₁ := sub_mem_jacquetSubmodule permThreeZeroSumRep hc v
  have hmem₂ := sub_mem_jacquetSubmodule permThreeZeroSumRep hcinv v
  have hsum_eq :
      v = -((1 / 3 : ℚ) • ((permThreeZeroSumRep c v - v) + (permThreeZeroSumRep c⁻¹ v - v))) := by
    apply Subtype.ext
    funext i
    have hv : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
    have hc0 : c⁻¹ 0 = 2 := by decide
    have hc1 : c⁻¹ 1 = 0 := by decide
    have hc2 : c⁻¹ 2 = 1 := by decide
    have h0 : c 0 = 1 := by decide
    have h1 : c 1 = 2 := by decide
    have h2 : c 2 = 0 := by decide
    simp only [Submodule.coe_neg, Submodule.coe_smul_of_tower, Submodule.coe_add,
      AddSubgroupClass.coe_sub, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      coe_permThreeZeroSumRep_apply, inv_inv, smul_eq_mul]
    fin_cases i
    · change v.1 0 = -((1 / 3 : ℚ) * ((v.1 (c⁻¹ 0) - v.1 0) + (v.1 (c 0) - v.1 0)))
      rw [hc0, h0]
      linarith
    · change v.1 1 = -((1 / 3 : ℚ) * ((v.1 (c⁻¹ 1) - v.1 1) + (v.1 (c 1) - v.1 1)))
      rw [hc1, h1]
      linarith
    · change v.1 2 = -((1 / 3 : ℚ) * ((v.1 (c⁻¹ 2) - v.1 2) + (v.1 (c 2) - v.1 2)))
      rw [hc2, h2]
      linarith
  rw [hsum_eq]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hmem₁ hmem₂))

/-- Negative non-vacuity witness for `IsSupercuspidalAlong`: there exist a subgroup and surjective
Levi projection on `Equiv.Perm (Fin 3)` together with a `[Nontrivial]` `ℚ`-representation that is
not supercuspidal along that projection. -/
theorem exists_nontrivial_not_isSupercuspidalAlong :
    ∃ (P : Subgroup (Equiv.Perm (Fin 3))) (π : P →* ℤˣ) (_ : Function.Surjective π)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (ρ : Representation ℚ (Equiv.Perm (Fin 3)) V),
      ¬ ρ.IsSupercuspidalAlong P π := by
  refine ⟨⊤, permThreeTopSign, surjective_permThreeTopSign, ℚ, inferInstance, inferInstance,
    inferInstance, trivial ℚ (Equiv.Perm (Fin 3)) ℚ, ?_⟩
  rw [isSupercuspidalAlong_iff_jacquetSubmodule_eq_top]
  intro htop
  have hbot : jacquetSubmodule ⊤ permThreeTopSign (trivial ℚ (Equiv.Perm (Fin 3)) ℚ) = ⊥ := by
    rw [eq_bot_iff, jacquetSubmodule_def, Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨_, x⟩, rfl⟩
    simp
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := hbot ▸ htop ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  exact one_ne_zero h1

end NonVacuityWitnesses

end Representation
