module

public import PaperLib.GroupTheory.FixedSubgroup.SubgroupTransfer

/-!
# Local Structure of Conjugate Fixed Subgroups, Trivial Quotient Actions, and Vanishing `H¹`

Building on `PaperLib.GroupTheory.FixedSubgroup.SubgroupTransfer`, this module establishes the
local normalizer and centralizer structure of `G`-conjugates of a subgroup
`A ≤ TauCeti.fixedSubgroup F` relative to an `F`-invariant normal subgroup `C₀ ◁ N_G(A)` contained
in `C_G(A)`:

1. **Conjugation transport of normalizers, centralizers, and normal subgroups**: canonical
   conjugation isomorphisms `Subgroup.normalizerConjMulEquiv` and
   `Subgroup.centralizerConjMulEquiv`, together with transported normal subgroups
   `Subgroup.conjNormalSubgroup`, `Subgroup.normalSubgroupInCentralizer`, and
   `Subgroup.conjNormalSubgroupInCentralizer`.
2. **Twisted fixed-subgroup isomorphisms**: for `g : G` with `wdot = g⁻¹ * F g ∈ N_G(A)`,
   conjugation by `g⁻¹` gives `C₀_w ⊓ fixedSubgroup F ≃* C₀^(wdot F)`, independent up to
   isomorphism of the coset lift `wdot` in `wdot * C₀` (under surjective twisted Lang map on `C₀`),
   and isomorphic to `C₀^F` whenever `wdot` induces an inner automorphism of `C₀`.
3. **Normalizer and centralizer quotient transfers**: under surjective `wdot`-twisted Lang map on
   `C₀`, canonical group isomorphisms `N_G(A_w)^F ⧸ (C₀_w)^F ≃* (N_G(A) ⧸ C₀)^(w F)` and
   `C_G(A_w)^F ⧸ (C₀_w)^F ≃* (C_G(A) ⧸ C₀)^(w F)` via
   `QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap`.
4. **Trivial quotient action and vanishing `H¹(N_G(A), C_G(A))`**: simplification to ordinary
   conjugacy classes and centralizers when `F` acts as the identity on `N_G(A) ⧸ C₀`, and existence
   of a `G`-conjugate `B ≤ fixedSubgroup F` with `N_G(B) ≤ fixedSubgroup F` and preserved
   normalizer and centralizer quotients when
   `Subsingleton (NonabelianH1 ↥(normalizer (A : Set G)) ↥(centralizer (A : Set G)))`.

## Main declarations

- `Subgroup.map_end_map_conj_eq_self_of_inv_mul_mem_normalizer`
- `Subgroup.normalizerConjMulEquiv`, `Subgroup.centralizerConjMulEquiv`,
  `Subgroup.conjNormalSubgroup`, `Subgroup.normalSubgroupInCentralizer`,
  `Subgroup.conjNormalSubgroupInCentralizer`
- `Subgroup.conjSubgroupFixedSubgroupMulEquiv`, `Subgroup.fixedSubgroupTwistedLiftMulEquiv`,
  `Subgroup.conjSubgroupFixedSubgroupMulEquivOfInner`
- `Subgroup.normalizerFixedSubgroupQuotientMulEquiv`,
  `Subgroup.centralizerFixedSubgroupQuotientMulEquiv`
- `Subgroup.fixedConjOrbitQuotientEquivCentralizerConjClasses`,
  `Subgroup.normalizerFixedSubgroupQuotientMulEquivCentralizer`,
  `Subgroup.centralizerFixedSubgroupQuotientMulEquivCentralizer`
- `Subgroup.exists_conj_normalizer_le_fixedSubgroup_of_subsingleton_H1`,
  `Subgroup.exists_conj_quotient_iso_of_subsingleton_H1`
- `Subgroup.exists_conj_quotient_iso_zmod_three_witness`
-/

@[expose] public section

namespace Subgroup

open TauCeti

section ConjugationTransport

variable {G : Type*} [Group G]

/-- If `A.map F = A` and `g⁻¹ * F g ∈ normalizer (A : Set G)`, then the inner conjugate
`A.map (MulAut.conj g).toMonoidHom` is also mapped onto itself by `F`. -/
theorem map_end_map_conj_eq_self_of_inv_mul_mem_normalizer {F : G →* G} {A : Subgroup G}
    (hA : A.map F = A) {g : G} (hw : g⁻¹ * F g ∈ normalizer (A : Set G)) :
    (A.map (MulAut.conj g).toMonoidHom).map F = A.map (MulAut.conj g).toMonoidHom := by
  rw [map_end_map_conj, hA]
  have h1 : (A.map (MulAut.conj (F g)).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = A := by
    rw [map_conj_comp]
    exact (map_conj_eq_self_iff A (g⁻¹ * F g)).mpr hw
  have h2 := congrArg (fun S : Subgroup G ↦ S.map (MulAut.conj g).toMonoidHom) h1
  rw [map_conj_comp, map_conj_comp, mul_inv_cancel, one_mul] at h2
  exact h2

/-- Group isomorphism `↥(normalizer (A : Set G)) ≃* ↥(normalizer ((A.map (MulAut.conj g)) : Set G))`
given by inner conjugation `x ↦ g * x * g⁻¹`. -/
def normalizerConjMulEquiv (A : Subgroup G) (g : G) :
    ↥(normalizer (A : Set G)) ≃*
      ↥(normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) where
  toFun n :=
    ⟨g * (n : G) * g⁻¹, by
      rw [normalizer_map_conj, mem_map_conj_iff]
      simp [mul_assoc]⟩
  invFun m :=
    ⟨g⁻¹ * (m : G) * g, by
      have hm : (m : G) ∈ (normalizer (A : Set G)).map (MulAut.conj g).toMonoidHom :=
        normalizer_map_conj A g ▸ m.2
      exact (mem_map_conj_iff _ g _).mp hm⟩
  left_inv n := Subtype.ext (by change g⁻¹ * (g * (n : G) * g⁻¹) * g = (n : G); group)
  right_inv m := Subtype.ext (by change g * (g⁻¹ * (m : G) * g) * g⁻¹ = (m : G); group)
  map_mul' n₁ n₂ := Subtype.ext (by
    change g * ((n₁ : G) * (n₂ : G)) * g⁻¹ = (g * (n₁ : G) * g⁻¹) * (g * (n₂ : G) * g⁻¹)
    group)

/-- Underlying element of `Subgroup.normalizerConjMulEquiv A g n`. -/
@[grind =]
theorem coe_normalizerConjMulEquiv_apply (A : Subgroup G) (g : G) (n : ↥(normalizer (A : Set G))) :
    (normalizerConjMulEquiv A g n : G) = g * (n : G) * g⁻¹ :=
  rfl

/-- Underlying element of `(Subgroup.normalizerConjMulEquiv A g).symm m`. -/
@[grind =]
theorem coe_normalizerConjMulEquiv_symm_apply (A : Subgroup G) (g : G)
    (m : ↥(normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G))) :
    ((normalizerConjMulEquiv A g).symm m : G) = g⁻¹ * (m : G) * g :=
  rfl

/-- Group isomorphism
`↥(centralizer (A : Set G)) ≃* ↥(centralizer ((A.map (MulAut.conj g)) : Set G))` given by inner
conjugation `x ↦ g * x * g⁻¹`. -/
def centralizerConjMulEquiv (A : Subgroup G) (g : G) :
    ↥(centralizer (A : Set G)) ≃*
      ↥(centralizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) where
  toFun c :=
    ⟨g * (c : G) * g⁻¹, by
      rw [centralizer_map_conj, mem_map_conj_iff]
      simp [mul_assoc]⟩
  invFun m :=
    ⟨g⁻¹ * (m : G) * g, by
      have hm : (m : G) ∈ (centralizer (A : Set G)).map (MulAut.conj g).toMonoidHom :=
        centralizer_map_conj A g ▸ m.2
      exact (mem_map_conj_iff _ g _).mp hm⟩
  left_inv c := Subtype.ext (by change g⁻¹ * (g * (c : G) * g⁻¹) * g = (c : G); group)
  right_inv m := Subtype.ext (by change g * (g⁻¹ * (m : G) * g) * g⁻¹ = (m : G); group)
  map_mul' c₁ c₂ := Subtype.ext (by
    change g * ((c₁ : G) * (c₂ : G)) * g⁻¹ = (g * (c₁ : G) * g⁻¹) * (g * (c₂ : G) * g⁻¹)
    group)

/-- Underlying element of `Subgroup.centralizerConjMulEquiv A g c`. -/
@[grind =]
theorem coe_centralizerConjMulEquiv_apply (A : Subgroup G) (g : G)
    (c : ↥(centralizer (A : Set G))) :
    (centralizerConjMulEquiv A g c : G) = g * (c : G) * g⁻¹ :=
  rfl

/-- Underlying element of `(Subgroup.centralizerConjMulEquiv A g).symm m`. -/
@[grind =]
theorem coe_centralizerConjMulEquiv_symm_apply (A : Subgroup G) (g : G)
    (m : ↥(centralizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G))) :
    ((centralizerConjMulEquiv A g).symm m : G) = g⁻¹ * (m : G) * g :=
  rfl

/-- Transport of a subgroup `C₀ ≤ ↥(normalizer (A : Set G))` to a subgroup of
`↥(normalizer ((A.map (MulAut.conj g)) : Set G))` via `Subgroup.normalizerConjMulEquiv A g`. -/
def conjNormalSubgroup {A : Subgroup G} (C₀ : Subgroup ↥(normalizer (A : Set G))) (g : G) :
    Subgroup ↥(normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) :=
  C₀.map (normalizerConjMulEquiv A g).toMonoidHom

/-- Structural unfolding equation for `Subgroup.conjNormalSubgroup`. -/
theorem conjNormalSubgroup_def {A : Subgroup G} (C₀ : Subgroup ↥(normalizer (A : Set G))) (g : G) :
    conjNormalSubgroup C₀ g = C₀.map (normalizerConjMulEquiv A g).toMonoidHom :=
  rfl

/-- If `C₀ ◁ ↥(normalizer (A : Set G))`, then `Subgroup.conjNormalSubgroup C₀ g` is normal in
`↥(normalizer ((A.map (MulAut.conj g)) : Set G))`. -/
instance instNormalConjNormalSubgroup {A : Subgroup G}
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal] (g : G) :
    (conjNormalSubgroup C₀ g).Normal :=
  Subgroup.Normal.map ‹C₀.Normal› (normalizerConjMulEquiv A g).toMonoidHom
    (normalizerConjMulEquiv A g).surjective

/-- Viewing `C₀ ≤ ↥(normalizer (A : Set G))` contained in `centralizer (A : Set G)` as a subgroup
of `↥(centralizer (A : Set G))`. -/
def normalSubgroupInCentralizer {A : Subgroup G} (C₀ : Subgroup ↥(normalizer (A : Set G)))
    (_hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) :
    Subgroup ↥(centralizer (A : Set G)) :=
  (C₀.map (normalizer (A : Set G)).subtype).subgroupOf (centralizer (A : Set G))

/-- Structural unfolding equation for `Subgroup.normalSubgroupInCentralizer`. -/
theorem normalSubgroupInCentralizer_def {A : Subgroup G} (C₀ : Subgroup ↥(normalizer (A : Set G)))
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) :
    normalSubgroupInCentralizer C₀ hC₀_le =
      (C₀.map (normalizer (A : Set G)).subtype).subgroupOf (centralizer (A : Set G)) :=
  rfl

/-- If `C₀ ◁ ↥(normalizer (A : Set G))`, then `Subgroup.normalSubgroupInCentralizer C₀ hC₀_le` is
normal in `↥(centralizer (A : Set G))`. -/
instance instNormalSubgroupInCentralizer {A : Subgroup G}
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) :
    (normalSubgroupInCentralizer C₀ hC₀_le).Normal where
  conj_mem c hc d := by
    rcases hc with ⟨x, hx, hxc⟩
    have hconj := ‹C₀.Normal›.conj_mem x hx ⟨(d : G), centralizer_le_normalizer (A : Set G) d.2⟩
    refine ⟨_, hconj, ?_⟩
    simpa [← hxc]

/-- Transport of `normalSubgroupInCentralizer C₀ hC₀_le` to a subgroup of
`↥(centralizer ((A.map (MulAut.conj g)) : Set G))` via `Subgroup.centralizerConjMulEquiv A g`. -/
def conjNormalSubgroupInCentralizer {A : Subgroup G} (C₀ : Subgroup ↥(normalizer (A : Set G)))
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) (g : G) :
    Subgroup ↥(centralizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) :=
  (normalSubgroupInCentralizer C₀ hC₀_le).map (centralizerConjMulEquiv A g).toMonoidHom

/-- Structural unfolding equation for `Subgroup.conjNormalSubgroupInCentralizer`. -/
theorem conjNormalSubgroupInCentralizer_def {A : Subgroup G}
    (C₀ : Subgroup ↥(normalizer (A : Set G)))
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) (g : G) :
    conjNormalSubgroupInCentralizer C₀ hC₀_le g =
      (normalSubgroupInCentralizer C₀ hC₀_le).map (centralizerConjMulEquiv A g).toMonoidHom :=
  rfl

/-- If `C₀ ◁ ↥(normalizer (A : Set G))`, then `Subgroup.conjNormalSubgroupInCentralizer C₀ hC₀_le g`
is normal in `↥(centralizer ((A.map (MulAut.conj g)) : Set G))`. -/
instance instNormalConjNormalSubgroupInCentralizer {A : Subgroup G}
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) (g : G) :
    (conjNormalSubgroupInCentralizer C₀ hC₀_le g).Normal :=
  Subgroup.Normal.map (instNormalSubgroupInCentralizer C₀ hC₀_le)
    (centralizerConjMulEquiv A g).toMonoidHom (centralizerConjMulEquiv A g).surjective

/-- If `C₀ ◁ N_G(A)` is preserved by `F_N`, then `normalSubgroupInCentralizer C₀ hC₀_le` is
preserved by `F_C`. -/
theorem mem_normalSubgroupInCentralizer_map {F : G →* G} {A : Subgroup G}
    (hA : A ≤ fixedSubgroup F) {C₀ : Subgroup ↥(normalizer (A : Set G))}
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G))
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    {c : ↥(centralizer (A : Set G))} (hc : c ∈ normalSubgroupInCentralizer C₀ hC₀_le) :
    ((centralizer (A : Set G)).restrictEnd F
      (fun _ hx ↦ mem_centralizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hx)) c ∈
      normalSubgroupInCentralizer C₀ hC₀_le := by
  rcases hc with ⟨x, hxC, hxc⟩
  refine ⟨_, hC₀_F x hxC, ?_⟩
  simp only [Subgroup.coe_subtype, Subgroup.coe_restrictEnd_apply]
  exact congrArg F hxc

end ConjugationTransport

section LocalStructure

variable {G : Type*} [Group G]

/-- **Local fixed-subgroup twist isomorphism**: for `A ≤ TauCeti.fixedSubgroup F`,
`C₀ ◁ ↥(normalizer (A : Set G))` preserved by `F`, and `g : G` with
`wdot = g⁻¹ * F g ∈ normalizer (A : Set G)`, inner conjugation by `g⁻¹` gives an explicit group
isomorphism from `((C₀.map N.subtype).map (MulAut.conj g)) ⊓ fixedSubgroup F` onto the fixed
subgroup of `C₀.restrictEnd (((MulAut.conj wdot).toMonoidHom).comp F_N) _`. -/
def conjSubgroupFixedSubgroupMulEquiv (F : G →* G) (A : Subgroup G) (hA : A ≤ fixedSubgroup F)
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (g : G) (hw : g⁻¹ * F g ∈ normalizer (A : Set G)) :
    ↥(((C₀.map (normalizer (A : Set G)).subtype).map (MulAut.conj g).toMonoidHom) ⊓
        fixedSubgroup F) ≃*
      ↥(fixedSubgroup (C₀.restrictEnd
        (((MulAut.conj (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G)))).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F ⟨g⁻¹ * F g, hw⟩ hx))) where
  toFun y :=
    ⟨⟨⟨g⁻¹ * (y : G) * g, by
        have hy := (mem_map_conj_iff _ g (y : G)).mp y.2.1
        rcases hy with ⟨x, _, hx⟩
        exact hx ▸ x.2⟩, by
        have hy := (mem_map_conj_iff _ g (y : G)).mp y.2.1
        rcases hy with ⟨x, hxC, hx⟩
        have hxeq : x = ⟨g⁻¹ * (y : G) * g, hx ▸ x.2⟩ := Subtype.ext hx
        exact hxeq ▸ hxC⟩, by
      rw [mem_fixedSubgroup]
      apply Subtype.ext
      apply Subtype.ext
      have hFy : F (y : G) = (y : G) := mem_fixedSubgroup.mp y.2.2
      simp only [Subgroup.coe_restrictEnd_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hFy]
      group⟩
  invFun x :=
    ⟨g * ((x : ↥C₀) : ↥(normalizer (A : Set G))) * g⁻¹,
      ⟨(mem_map_conj_iff _ g _).mpr (by
        simp [mul_assoc]),
      by
        change g * (((x : ↥C₀) : ↥(normalizer (A : Set G))) : G) * g⁻¹ ∈ fixedSubgroup F
        rw [mem_fixedSubgroup]
        have hx : (g⁻¹ * F g) * F ((x : ↥C₀) : G) * (g⁻¹ * F g)⁻¹ = ((x : ↥C₀) : G) := by
          have hval := congrArg (fun z : ↥C₀ ↦ (z : G)) (mem_fixedSubgroup.mp x.2)
          simpa [Subgroup.coe_restrictEnd_apply, MulAut.conj_apply] using hval
        rw [map_mul, map_mul, map_inv]
        have h1 := congrArg (fun z ↦ g * z * g⁻¹) hx
        simpa [mul_assoc] using h1⟩⟩
  left_inv y := Subtype.ext (by change g * (g⁻¹ * (y : G) * g) * g⁻¹ = (y : G); group)
  right_inv x := Subtype.ext (Subtype.ext (Subtype.ext (by
    change g⁻¹ * (g * (((x : ↥C₀) : ↥(normalizer (A : Set G))) : G) * g⁻¹) * g =
      (((x : ↥C₀) : ↥(normalizer (A : Set G))) : G)
    group)))
  map_mul' y₁ y₂ := Subtype.ext (Subtype.ext (Subtype.ext (by
    change g⁻¹ * ((y₁ : G) * (y₂ : G)) * g = (g⁻¹ * (y₁ : G) * g) * (g⁻¹ * (y₂ : G) * g)
    group)))

/-- Applying `Subgroup.conjSubgroupFixedSubgroupMulEquiv` conjugates by `g⁻¹`. -/
@[simp↓, grind =]
theorem coe_conjSubgroupFixedSubgroupMulEquiv_apply (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F) (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (g : G) (hw : g⁻¹ * F g ∈ normalizer (A : Set G))
    (y : ↥(((C₀.map (normalizer (A : Set G)).subtype).map (MulAut.conj g).toMonoidHom) ⊓
      fixedSubgroup F)) :
    (((conjSubgroupFixedSubgroupMulEquiv F A hA C₀ hC₀_F g hw y : ↥C₀) :
      ↥(normalizer (A : Set G))) : G) = g⁻¹ * (y : G) * g :=
  rfl

/-- Applying `(Subgroup.conjSubgroupFixedSubgroupMulEquiv ...).symm` conjugates by `g`. -/
@[simp↓, grind =]
theorem coe_conjSubgroupFixedSubgroupMulEquiv_symm_apply (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F) (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (g : G) (hw : g⁻¹ * F g ∈ normalizer (A : Set G))
    (x : ↥(fixedSubgroup (C₀.restrictEnd
      (((MulAut.conj (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G)))).toMonoidHom).comp
        ((normalizer (A : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
      (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F ⟨g⁻¹ * F g, hw⟩ hx)))) :
    ((conjSubgroupFixedSubgroupMulEquiv F A hA C₀ hC₀_F g hw).symm x : G) =
      g * (((x : ↥C₀) : ↥(normalizer (A : Set G))) : G) * g⁻¹ :=
  rfl

/-- **Coset-lift independence of the twisted fixed subgroup**: if `w₁, w₂ ∈ H` represent the same
coset in `H ⧸ C₀` and the `w₁`-twisted Lang map on `C₀` is surjective, then the `w₂`-twisted and
`w₁`-twisted fixed subgroups of `C₀` are isomorphic. -/
noncomputable def fixedSubgroupTwistedLiftMulEquiv {H : Type*} [Group H] (F_H : H →* H)
    (C₀ : Subgroup H) [C₀.Normal] (hC₀ : ∀ x ∈ C₀, F_H x ∈ C₀)
    {w₁ w₂ : H} (hw : (QuotientGroup.mk w₁ : H ⧸ C₀) = QuotientGroup.mk w₂)
    (hlang : Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd (((MulAut.conj w₁).toMonoidHom).comp F_H)
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_H hC₀ w₁ hx)))) :
    ↥(fixedSubgroup (C₀.restrictEnd (((MulAut.conj w₂).toMonoidHom).comp F_H)
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_H hC₀ w₂ hx))) ≃*
      ↥(fixedSubgroup (C₀.restrictEnd (((MulAut.conj w₁).toMonoidHom).comp F_H)
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_H hC₀ w₁ hx))) :=
  let F₁ := C₀.restrictEnd (((MulAut.conj w₁).toMonoidHom).comp F_H)
    (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_H hC₀ w₁ hx)
  let F₂ := C₀.restrictEnd (((MulAut.conj w₂).toMonoidHom).comp F_H)
    (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_H hC₀ w₂ hx)
  have hc_mem : w₂ * w₁⁻¹ ∈ C₀ := by
    rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
    exact hw.symm
  let c : ↥C₀ := ⟨w₂ * w₁⁻¹, hc_mem⟩
  let d : ↥C₀ := Classical.choose (hlang c)
  have hd : MonoidHom.commutatorMap F₁ d = c := Classical.choose_spec (hlang c)
  have hF₂_eq : F₂ = ((MulAut.conj (MonoidHom.commutatorMap F₁ d)).toMonoidHom).comp F₁ := by
    ext x
    rw [hd]
    simp only [F₂, F₁, c, Subgroup.coe_restrictEnd_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  (MulEquiv.subgroupCongr (congrArg fixedSubgroup hF₂_eq)).trans
    (MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv F₁ d)

/-- If `wdot = g⁻¹ * F g` acts as an inner automorphism on `C₀` and the untwisted Lang map on `C₀`
is surjective, then `(C₀_w) ⊓ fixedSubgroup F` is isomorphic to
`fixedSubgroup (C₀.restrictEnd F_N)`. -/
noncomputable def conjSubgroupFixedSubgroupMulEquivOfInner (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F) (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (hlangC₀ : Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        ((normalizer (A : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
        hC₀_F)))
    (g : G) (hw : g⁻¹ * F g ∈ normalizer (A : Set G))
    (hinner : ∃ c : ↥C₀, ∀ x : ↥C₀,
      (g⁻¹ * F g) * ((x : ↥(normalizer (A : Set G))) : G) * (g⁻¹ * F g)⁻¹ =
        ((c : ↥(normalizer (A : Set G))) : G) * ((x : ↥(normalizer (A : Set G))) : G) *
          ((c : ↥(normalizer (A : Set G))) : G)⁻¹) :
    ↥(((C₀.map (normalizer (A : Set G)).subtype).map (MulAut.conj g).toMonoidHom) ⊓
        fixedSubgroup F) ≃*
      ↥(fixedSubgroup (C₀.restrictEnd
        ((normalizer (A : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
        hC₀_F)) :=
  let F_N := (normalizer (A : Set G)).restrictEnd F
    (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)
  let F₀ := C₀.restrictEnd F_N hC₀_F
  let c : ↥C₀ := Classical.choose hinner
  have hc : ∀ x : ↥C₀, (g⁻¹ * F g) * ((x : ↥(normalizer (A : Set G))) : G) * (g⁻¹ * F g)⁻¹ =
      ((c : ↥(normalizer (A : Set G))) : G) * ((x : ↥(normalizer (A : Set G))) : G) *
        ((c : ↥(normalizer (A : Set G))) : G)⁻¹ := Classical.choose_spec hinner
  let d : ↥C₀ := Classical.choose (hlangC₀ c)
  have hd : MonoidHom.commutatorMap F₀ d = c := Classical.choose_spec (hlangC₀ c)
  have hFw_eq : C₀.restrictEnd
      (((MulAut.conj (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G)))).toMonoidHom).comp F_N)
      (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_N hC₀_F ⟨g⁻¹ * F g, hw⟩ hx) =
      ((MulAut.conj (MonoidHom.commutatorMap F₀ d)).toMonoidHom).comp F₀ := by
    ext x
    rw [hd]
    have hstep := hc (F₀ x)
    simpa [F₀, F_N, MulAut.conj_apply] using hstep
  (conjSubgroupFixedSubgroupMulEquiv F A hA C₀ hC₀_F g hw).trans
    ((MulEquiv.subgroupCongr (congrArg fixedSubgroup hFw_eq)).trans
      (MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv F₀ d))

/-- **Normalizer quotient transfer**: for `A ≤ TauCeti.fixedSubgroup F`, `C₀ ◁ N_G(A)` preserved by
`F`, and `g : G` with `wdot = g⁻¹ * F g ∈ N_G(A)` such that the `wdot`-twisted Lang map on `C₀` is
surjective, `N_G(A_w)^F ⧸ (C₀_w)^F ≃* (N_G(A) ⧸ C₀)^(w F)` where `w = QuotientGroup.mk wdot`. -/
noncomputable def normalizerFixedSubgroupQuotientMulEquiv (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (g : G) (hw : g⁻¹ * F g ∈ normalizer (A : Set G))
    (hlang_w : Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G)))).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F ⟨g⁻¹ * F g, hw⟩ hx)))) :
    let A_w := A.map (MulAut.conj g).toMonoidHom
    let hAw_map := map_end_map_conj_eq_self_of_inv_mul_mem_normalizer
      (map_eq_self_of_le_fixedSubgroup hA) hw
    ↥(fixedSubgroup ((normalizer (A_w : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq hAw_map hn))) ⧸
      (conjNormalSubgroup C₀ g).subgroupOf
        (fixedSubgroup ((normalizer (A_w : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq hAw_map hn))) ≃*
      ↥(fixedSubgroup
        (((MulAut.conj (QuotientGroup.mk
            (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G))) :
              ↥(normalizer (A : Set G)) ⧸ C₀)).toMonoidHom).comp
          (QuotientGroup.descendEnd C₀
            ((normalizer (A : Set G)).restrictEnd F
              (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
            hC₀_F))) := by
  intro A_w hAw_map
  let hN : ∀ n ∈ normalizer (A : Set G), F n ∈ normalizer (A : Set G) :=
    fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn
  let F_N := (normalizer (A : Set G)).restrictEnd F hN
  let wdot : ↥(normalizer (A : Set G)) := ⟨g⁻¹ * F g, hw⟩
  let F_w := ((MulAut.conj wdot).toMonoidHom).comp F_N
  let F_Nw := (normalizer (A_w : Set G)).restrictEnd F
    (fun _ hn ↦ mem_normalizer_map_of_map_eq hAw_map hn)
  have hinter : (normalizerConjMulEquiv A g).symm.toMonoidHom.comp F_Nw =
      F_w.comp (normalizerConjMulEquiv A g).symm.toMonoidHom := by
    ext m
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, F_Nw, F_w, F_N, wdot,
      Subgroup.coe_restrictEnd_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [coe_normalizerConjMulEquiv_symm_apply, coe_normalizerConjMulEquiv_symm_apply,
      Subgroup.coe_restrictEnd_apply, map_mul, map_mul, map_inv]
    group
  let eFix : ↥(fixedSubgroup F_Nw) ≃* ↥(fixedSubgroup F_w) :=
    fixedSubgroupCongr (normalizerConjMulEquiv A g).symm hinter
  have hsub_map : ((conjNormalSubgroup C₀ g).subgroupOf (fixedSubgroup F_Nw)).map eFix.toMonoidHom =
      C₀.subgroupOf (fixedSubgroup F_w) := by
    ext x
    rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, ⟨c, hc, hcy⟩, rfl⟩
      have hval : (eFix y : ↥(normalizer (A : Set G))) = c := by
        apply Subtype.ext
        have hcy' : (y : G) = g * (c : G) * g⁻¹ := (congrArg Subtype.val hcy).symm
        have he := congrArg Subtype.val
          (coe_fixedSubgroupCongr_apply (normalizerConjMulEquiv A g).symm hinter y)
        rw [he, coe_normalizerConjMulEquiv_symm_apply, hcy']
        group
      exact hval ▸ hc
    · intro hx
      refine ⟨eFix.symm x, ?_, eFix.apply_symm_apply x⟩
      refine ⟨(x : ↥(normalizer (A : Set G))), hx, ?_⟩
      exact (coe_fixedSubgroupCongr_symm_apply (normalizerConjMulEquiv A g).symm hinter x).symm
  let eQ₁ : ↥(fixedSubgroup F_Nw) ⧸ (conjNormalSubgroup C₀ g).subgroupOf (fixedSubgroup F_Nw) ≃*
      ↥(fixedSubgroup F_w) ⧸ C₀.subgroupOf (fixedSubgroup F_w) :=
    QuotientGroup.congr _ _ eFix hsub_map
  let eQ₂ := QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap C₀ F_w
    (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ F_N hC₀_F wdot hx) hlang_w
  exact eQ₁.trans (eQ₂.trans
    (MulEquiv.subgroupCongr (congrArg fixedSubgroup
      (QuotientGroup.descendEnd_conj_comp C₀ F_N hC₀_F wdot))))

/-- **Centralizer quotient transfer**: for `A ≤ TauCeti.fixedSubgroup F`, `C₀ ◁ N_G(A)` contained in
`C_G(A)` and preserved by `F`, and `g : G` with `wdot = g⁻¹ * F g ∈ C_G(A)` such that the
`wdot`-twisted Lang map on `C₀` is surjective, `C_G(A_w)^F ⧸ (C₀_w)^F ≃* (C_G(A) ⧸ C₀)^(w F)`. -/
noncomputable def centralizerFixedSubgroupQuotientMulEquiv (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G))
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (g : G) (hw : g⁻¹ * F g ∈ centralizer (A : Set G))
    (hlang_w : Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj (⟨g⁻¹ * F g, centralizer_le_normalizer (A : Set G) hw⟩ :
            ↥(normalizer (A : Set G)))).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F
          ⟨g⁻¹ * F g, centralizer_le_normalizer (A : Set G) hw⟩ hx)))) :
    let A_w := A.map (MulAut.conj g).toMonoidHom
    let hAw_map := map_eq_self_of_le_fixedSubgroup ((map_conj_le_fixedSubgroup_iff hA g).mpr hw)
    let C₀C := normalSubgroupInCentralizer C₀ hC₀_le
    let F_C := (centralizer (A : Set G)).restrictEnd F
      (fun _ hc ↦ mem_centralizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hc)
    ↥(fixedSubgroup ((centralizer (A_w : Set G)).restrictEnd F
        (fun _ hc ↦ mem_centralizer_map_of_map_eq hAw_map hc))) ⧸
      (conjNormalSubgroupInCentralizer C₀ hC₀_le g).subgroupOf
        (fixedSubgroup ((centralizer (A_w : Set G)).restrictEnd F
          (fun _ hc ↦ mem_centralizer_map_of_map_eq hAw_map hc))) ≃*
      ↥(fixedSubgroup
        (((MulAut.conj (QuotientGroup.mk
            (⟨g⁻¹ * F g, hw⟩ : ↥(centralizer (A : Set G))) :
              ↥(centralizer (A : Set G)) ⧸ C₀C)).toMonoidHom).comp
          (QuotientGroup.descendEnd C₀C F_C
            (fun _ hx ↦ mem_normalSubgroupInCentralizer_map hA hC₀_le hC₀_F hx)))) := by
  intro A_w hAw_map C₀C F_C
  let hC₀C_F : ∀ x ∈ C₀C, F_C x ∈ C₀C :=
    fun _ hx ↦ mem_normalSubgroupInCentralizer_map hA hC₀_le hC₀_F hx
  let wdotC : ↥(centralizer (A : Set G)) := ⟨g⁻¹ * F g, hw⟩
  let F_Cw := ((MulAut.conj wdotC).toMonoidHom).comp F_C
  let F_Cw_dst := (centralizer (A_w : Set G)).restrictEnd F
    (fun _ hc ↦ mem_centralizer_map_of_map_eq hAw_map hc)
  have hinter : (centralizerConjMulEquiv A g).symm.toMonoidHom.comp F_Cw_dst =
      F_Cw.comp (centralizerConjMulEquiv A g).symm.toMonoidHom := by
    ext m
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, F_Cw_dst, F_Cw, F_C, wdotC,
      Subgroup.coe_restrictEnd_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [coe_centralizerConjMulEquiv_symm_apply, coe_centralizerConjMulEquiv_symm_apply,
      Subgroup.coe_restrictEnd_apply, map_mul, map_mul, map_inv]
    group
  let eFix : ↥(fixedSubgroup F_Cw_dst) ≃* ↥(fixedSubgroup F_Cw) :=
    fixedSubgroupCongr (centralizerConjMulEquiv A g).symm hinter
  have hsub_map : ((conjNormalSubgroupInCentralizer C₀ hC₀_le g).subgroupOf
        (fixedSubgroup F_Cw_dst)).map eFix.toMonoidHom =
      C₀C.subgroupOf (fixedSubgroup F_Cw) := by
    ext x
    rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, ⟨c, hc, hcy⟩, rfl⟩
      have hval : (eFix y : ↥(centralizer (A : Set G))) = c := by
        apply Subtype.ext
        have hcy' : (y : G) = g * (c : G) * g⁻¹ := (congrArg Subtype.val hcy).symm
        have he := congrArg Subtype.val
          (coe_fixedSubgroupCongr_apply (centralizerConjMulEquiv A g).symm hinter y)
        rw [he, coe_centralizerConjMulEquiv_symm_apply, hcy']
        group
      exact hval ▸ hc
    · intro hx
      refine ⟨eFix.symm x, ?_, eFix.apply_symm_apply x⟩
      refine ⟨(x : ↥(centralizer (A : Set G))), hx, ?_⟩
      exact (coe_fixedSubgroupCongr_symm_apply (centralizerConjMulEquiv A g).symm hinter x).symm
  let eQ₁ : ↥(fixedSubgroup F_Cw_dst) ⧸
        (conjNormalSubgroupInCentralizer C₀ hC₀_le g).subgroupOf (fixedSubgroup F_Cw_dst) ≃*
      ↥(fixedSubgroup F_Cw) ⧸ C₀C.subgroupOf (fixedSubgroup F_Cw) :=
    QuotientGroup.congr _ _ eFix hsub_map
  have hlang_C : Function.Surjective (MonoidHom.commutatorMap
      (C₀C.restrictEnd F_Cw
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀C F_C hC₀C_F wdotC hx))) := by
    intro y
    rcases y.2 with ⟨x, hxC, hxy⟩
    obtain ⟨k, hk⟩ := hlang_w ⟨x, hxC⟩
    have hkC : ((k : ↥(normalizer (A : Set G))) : G) ∈ centralizer (A : Set G) :=
      hC₀_le ⟨k.1, k.2, rfl⟩
    refine ⟨⟨⟨((k : ↥(normalizer (A : Set G))) : G), hkC⟩, ⟨k.1, k.2, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hval := congrArg (fun z : ↥C₀ ↦ ((z : ↥(normalizer (A : Set G))) : G)) hk
    have hval' : ((k : ↥(normalizer (A : Set G))) : G) *
        (g⁻¹ * F g * ((F ((k : ↥(normalizer (A : Set G))) : G))⁻¹ * ((F g)⁻¹ * g))) = (x : G) := by
      simpa [MonoidHom.commutatorMap_apply, div_eq_mul_inv, Subgroup.coe_restrictEnd_apply,
        MulAut.conj_apply] using hval
    have hxy' : (x : G) = ((y : ↥(centralizer (A : Set G))) : G) := hxy
    simpa [MonoidHom.commutatorMap_apply, div_eq_mul_inv, F_Cw, F_C, wdotC,
      Subgroup.coe_restrictEnd_apply, MulAut.conj_apply] using hval'.trans hxy'
  let eQ₂ := QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap C₀C F_Cw
    (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀C F_C hC₀C_F wdotC hx) hlang_C
  exact eQ₁.trans (eQ₂.trans
    (MulEquiv.subgroupCongr (congrArg fixedSubgroup
      (QuotientGroup.descendEnd_conj_comp C₀C F_C hC₀C_F wdotC))))

end LocalStructure

section TrivialQuotientAndH1

variable {G : Type*} [Group G]

/-- When `F` induces the identity on `N_G(A) ⧸ C₀`, the `G^F`-conjugacy classes of subgroups of
`G^F` that are `G`-conjugate to `A` biject with ordinary `(N_G(A) ⧸ C₀)`-conjugacy classes
represented in `C_G(A) ⧸ C₀`. -/
noncomputable def fixedConjOrbitQuotientEquivCentralizerConjClasses (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G))
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (hlangC₀ : ∀ w : ↥(normalizer (A : Set G)), Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F w hx))))
    (hid : QuotientGroup.descendEnd C₀
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
      hC₀_F = MonoidHom.id (↥(normalizer (A : Set G)) ⧸ C₀)) :
    MulAction.orbitRel.Quotient ↥(fixedSubgroup F) (FixedConjOrbit F A) ≃
      { q : ConjClasses (↥(normalizer (A : Set G)) ⧸ C₀) //
        ∃ c : ↥(centralizer (A : Set G)),
          q = ConjClasses.mk (QuotientGroup.mk
            (⟨(c : G), centralizer_le_normalizer (A : Set G) c.2⟩ :
              ↥(normalizer (A : Set G)))) } :=
  let e1 := fixedConjOrbitQuotientEquivCentralizerTwistedClasses F A hA hlang C₀ hC₀_le hC₀_F
    hlangC₀
  let eId : MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd C₀
        ((normalizer (A : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
        hC₀_F) ≃
      ConjClasses (↥(normalizer (A : Set G)) ⧸ C₀) :=
    (Equiv.cast (congrArg MonoidHom.TwistedConjClasses hid)).trans
      (MonoidHom.TwistedConjClasses.equivConjClasses _)
  have hpred : ∀ q,
      (∃ c : ↥(centralizer (A : Set G)),
        q = MonoidHom.TwistedConjClasses.mk _
          (QuotientGroup.mk
            (⟨(c : G), centralizer_le_normalizer (A : Set G) c.2⟩ :
              ↥(normalizer (A : Set G))))) ↔
      (∃ c : ↥(centralizer (A : Set G)),
        eId q = ConjClasses.mk (QuotientGroup.mk
          (⟨(c : G), centralizer_le_normalizer (A : Set G) c.2⟩ :
            ↥(normalizer (A : Set G))))) := by
    intro q
    have hmk : ∀ x : ↥(normalizer (A : Set G)) ⧸ C₀,
        eId (MonoidHom.TwistedConjClasses.mk _ x) = ConjClasses.mk x := by
      intro x
      change MonoidHom.TwistedConjClasses.equivConjClasses _
        (cast (congrArg MonoidHom.TwistedConjClasses hid)
          (MonoidHom.TwistedConjClasses.mk _ x)) = ConjClasses.mk x
      revert hid
      generalize QuotientGroup.descendEnd C₀ _ hC₀_F = F_bar
      rintro rfl
      rfl
    refine exists_congr fun c ↦ ?_
    rw [← hmk]
    exact ⟨fun h ↦ congrArg eId h, fun h ↦ eId.injective h⟩
  e1.trans (Equiv.subtypeEquiv eId hpred)

/-- When `F` induces the identity on `N_G(A) ⧸ C₀`, the normalizer quotient
`N_G(A_w)^F ⧸ (C₀_w)^F` is isomorphic to the centralizer of `w` in `N_G(A) ⧸ C₀`. -/
noncomputable def normalizerFixedSubgroupQuotientMulEquivCentralizer (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (hid : QuotientGroup.descendEnd C₀
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
      hC₀_F = MonoidHom.id (↥(normalizer (A : Set G)) ⧸ C₀))
    (g : G) (hw : g⁻¹ * F g ∈ normalizer (A : Set G))
    (hlang_w : Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G)))).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F ⟨g⁻¹ * F g, hw⟩ hx)))) :
    let A_w := A.map (MulAut.conj g).toMonoidHom
    let hAw_map := map_end_map_conj_eq_self_of_inv_mul_mem_normalizer
      (map_eq_self_of_le_fixedSubgroup hA) hw
    ↥(fixedSubgroup ((normalizer (A_w : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq hAw_map hn))) ⧸
      (conjNormalSubgroup C₀ g).subgroupOf
        (fixedSubgroup ((normalizer (A_w : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq hAw_map hn))) ≃*
      ↥(centralizer ({(QuotientGroup.mk
        (⟨g⁻¹ * F g, hw⟩ : ↥(normalizer (A : Set G))) :
          ↥(normalizer (A : Set G)) ⧸ C₀)} : Set (↥(normalizer (A : Set G)) ⧸ C₀))) := by
  intro A_w hAw_map
  let w : ↥(normalizer (A : Set G)) ⧸ C₀ := QuotientGroup.mk ⟨g⁻¹ * F g, hw⟩
  have hfix_eq : fixedSubgroup (((MulAut.conj w).toMonoidHom).comp
      (QuotientGroup.descendEnd C₀
        ((normalizer (A : Set G)).restrictEnd F
          (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
        hC₀_F)) = centralizer ({w} : Set (↥(normalizer (A : Set G)) ⧸ C₀)) := by
    rw [hid, MonoidHom.comp_id, MulEquiv.toMonoidHom_eq_coe, MulAut.fixedSubgroup_conj]
  exact (normalizerFixedSubgroupQuotientMulEquiv F A hA C₀ hC₀_F g hw hlang_w).trans
    (MulEquiv.subgroupCongr hfix_eq)

/-- When `F` induces the identity on `N_G(A) ⧸ C₀`, the centralizer quotient
`C_G(A_w)^F ⧸ (C₀_w)^F` is isomorphic to the centralizer of `w` in `C_G(A) ⧸ C₀`. -/
noncomputable def centralizerFixedSubgroupQuotientMulEquivCentralizer (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G))
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (hid : QuotientGroup.descendEnd C₀
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
      hC₀_F = MonoidHom.id (↥(normalizer (A : Set G)) ⧸ C₀))
    (g : G) (hw : g⁻¹ * F g ∈ centralizer (A : Set G))
    (hlang_w : Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj (⟨g⁻¹ * F g, centralizer_le_normalizer (A : Set G) hw⟩ :
            ↥(normalizer (A : Set G)))).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F
          ⟨g⁻¹ * F g, centralizer_le_normalizer (A : Set G) hw⟩ hx)))) :
    let A_w := A.map (MulAut.conj g).toMonoidHom
    let hAw_map := map_eq_self_of_le_fixedSubgroup ((map_conj_le_fixedSubgroup_iff hA g).mpr hw)
    let C₀C := normalSubgroupInCentralizer C₀ hC₀_le
    ↥(fixedSubgroup ((centralizer (A_w : Set G)).restrictEnd F
        (fun _ hc ↦ mem_centralizer_map_of_map_eq hAw_map hc))) ⧸
      (conjNormalSubgroupInCentralizer C₀ hC₀_le g).subgroupOf
        (fixedSubgroup ((centralizer (A_w : Set G)).restrictEnd F
          (fun _ hc ↦ mem_centralizer_map_of_map_eq hAw_map hc))) ≃*
      ↥(centralizer ({(QuotientGroup.mk
        (⟨g⁻¹ * F g, hw⟩ : ↥(centralizer (A : Set G))) :
          ↥(centralizer (A : Set G)) ⧸ C₀C)} : Set (↥(centralizer (A : Set G)) ⧸ C₀C))) := by
  intro A_w hAw_map C₀C
  let F_C := (centralizer (A : Set G)).restrictEnd F
    (fun _ hc ↦ mem_centralizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hc)
  let hC₀C_F : ∀ x ∈ C₀C, F_C x ∈ C₀C :=
    fun _ hx ↦ mem_normalSubgroupInCentralizer_map hA hC₀_le hC₀_F hx
  have hidC : QuotientGroup.descendEnd C₀C F_C hC₀C_F = MonoidHom.id _ := by
    refine MonoidHom.ext fun q ↦ ?_
    induction q using QuotientGroup.induction_on with
    | H c =>
      rw [QuotientGroup.descendEnd_mk, MonoidHom.id_apply, QuotientGroup.eq]
      let n : ↥(normalizer (A : Set G)) := ⟨(c : G), centralizer_le_normalizer (A : Set G) c.2⟩
      have hqN : QuotientGroup.descendEnd C₀ _ hC₀_F (QuotientGroup.mk n) = QuotientGroup.mk n :=
        DFunLike.congr_fun hid (QuotientGroup.mk n)
      rw [QuotientGroup.descendEnd_mk, QuotientGroup.eq] at hqN
      refine ⟨_, hqN, ?_⟩
      simp [F_C, n, Subgroup.coe_restrictEnd_apply]
  let wC : ↥(centralizer (A : Set G)) ⧸ C₀C := QuotientGroup.mk ⟨g⁻¹ * F g, hw⟩
  have hfix_eq : fixedSubgroup (((MulAut.conj wC).toMonoidHom).comp
      (QuotientGroup.descendEnd C₀C F_C hC₀C_F)) =
      centralizer ({wC} : Set (↥(centralizer (A : Set G)) ⧸ C₀C)) := by
    rw [hidC, MonoidHom.comp_id, MulEquiv.toMonoidHom_eq_coe, MulAut.fixedSubgroup_conj]
  exact (centralizerFixedSubgroupQuotientMulEquiv F A hA C₀ hC₀_le hC₀_F g hw hlang_w).trans
    (MulEquiv.subgroupCongr hfix_eq)

/-- **Vanishing `H¹` normalizer-fixing conjugate**: if `A ≤ TauCeti.fixedSubgroup F`,
`MonoidHom.commutatorMap F` is surjective, and
`Subsingleton (NonabelianH1 ↥(normalizer (A : Set G)) ↥(centralizer (A : Set G)))`,
then there exists `g : G` with `g⁻¹ * F g ∈ C_G(A)` such that `B = A.map (MulAut.conj g)` satisfies
`B ≤ fixedSubgroup F` and `normalizer (B : Set G) ≤ fixedSubgroup F`. -/
theorem exists_conj_normalizer_le_fixedSubgroup_of_subsingleton_H1 (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    [Subsingleton (MulDistribMulAction.NonabelianH1 ↥(normalizer (A : Set G))
      ↥(centralizer (A : Set G)))] :
    ∃ g : G,
      g⁻¹ * F g ∈ centralizer (A : Set G) ∧
      A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F ∧
      normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ≤ fixedSubgroup F := by
  have htriv : MulDistribMulAction.NonabelianH1.mk (normalizerCentralizerCocycle F A hA) = 1 :=
    Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := MulDistribMulAction.NonabelianH1.mk_eq_one_iff.mp htriv
  have hright : Function.Surjective (fun g : G ↦ g⁻¹ * F g) :=
    (MonoidHom.surjective_inv_mul_iff_surjective_commutatorMap F).mpr hlang
  obtain ⟨g, hg⟩ := hright (a : G)
  have hg' : g⁻¹ * F g = (a : G) := hg
  have hBg : A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F :=
    (map_conj_le_fixedSubgroup_iff hA g).mpr (hg' ▸ a.2)
  refine ⟨g, hg' ▸ a.2, hBg, ?_⟩
  intro m hm
  rw [normalizer_map_conj, mem_map_conj_iff] at hm
  let n : ↥(normalizer (A : Set G)) := ⟨g⁻¹ * m * g, hm⟩
  have hFn : F (n : G) = (a : G)⁻¹ * (n : G) * (a : G) := by
    have hstep := congrArg Subtype.val (ha n)
    simp only [coe_normalizerCentralizerCocycle_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      coe_normalizer_smul_centralizer] at hstep
    have h1 := congrArg (fun z ↦ z * (n : G)) hstep
    simpa [mul_assoc] using h1
  have hFg : F g = g * (a : G) := eq_mul_of_inv_mul_eq hg'
  rw [mem_fixedSubgroup]
  have hm_eq : m = g * (n : G) * g⁻¹ := by simp [n, mul_assoc]
  rw [hm_eq, map_mul, map_mul, map_inv, hFg, hFn]
  group

/-- **Vanishing `H¹` quotient preservation and conjugacy-class descent**: if
`A ≤ TauCeti.fixedSubgroup F`, `MonoidHom.commutatorMap F` is surjective, and
`Subsingleton (NonabelianH1 ↥(normalizer (A : Set G)) ↥(centralizer (A : Set G)))`,
then for any normal subgroup `C₀ ◁ N_G(A)` contained in `C_G(A)`, there exists a `G`-conjugate
`B = A.map (MulAut.conj g) ≤ fixedSubgroup F` such that `F` induces the identity on
`N_G(B) ⧸ C₀_B`, `N_G(B)^F ⧸ (C₀_B)^F ≃* N_G(A) ⧸ C₀`, and
`C_G(B)^F ⧸ (C₀_B)^F ≃* C_G(A) ⧸ C₀`. -/
theorem exists_conj_quotient_iso_of_subsingleton_H1 (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    [Subsingleton (MulDistribMulAction.NonabelianH1 ↥(normalizer (A : Set G))
      ↥(centralizer (A : Set G)))]
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G)) :
    ∃ g : G,
      let B := A.map (MulAut.conj g).toMonoidHom
      ∃ hB : B ≤ fixedSubgroup F,
        let hNB : ∀ n ∈ normalizer (B : Set G), F n ∈ normalizer (B : Set G) :=
          fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hB) hn
        let hCB : ∀ c ∈ centralizer (B : Set G), F c ∈ centralizer (B : Set G) :=
          fun _ hc ↦ mem_centralizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hB) hc
        let C₀B := conjNormalSubgroup C₀ g
        let C₀CB := conjNormalSubgroupInCentralizer C₀ hC₀_le g
        (∃ hC₀B : ∀ x ∈ C₀B, ((normalizer (B : Set G)).restrictEnd F hNB) x ∈ C₀B,
          QuotientGroup.descendEnd C₀B ((normalizer (B : Set G)).restrictEnd F hNB) hC₀B =
            MonoidHom.id (↥(normalizer (B : Set G)) ⧸ C₀B)) ∧
        Nonempty
          (↥(fixedSubgroup ((normalizer (B : Set G)).restrictEnd F hNB)) ⧸
            C₀B.subgroupOf (fixedSubgroup ((normalizer (B : Set G)).restrictEnd F hNB)) ≃*
            ↥(normalizer (A : Set G)) ⧸ C₀) ∧
        Nonempty
          (↥(fixedSubgroup ((centralizer (B : Set G)).restrictEnd F hCB)) ⧸
            C₀CB.subgroupOf (fixedSubgroup ((centralizer (B : Set G)).restrictEnd F hCB)) ≃*
            ↥(centralizer (A : Set G)) ⧸ normalSubgroupInCentralizer C₀ hC₀_le) := by
  obtain ⟨g, _, hB, hNB_fix⟩ := exists_conj_normalizer_le_fixedSubgroup_of_subsingleton_H1 F A hA
    hlang
  let B := A.map (MulAut.conj g).toMonoidHom
  let hNB : ∀ n ∈ normalizer (B : Set G), F n ∈ normalizer (B : Set G) :=
    fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hB) hn
  let hCB : ∀ c ∈ centralizer (B : Set G), F c ∈ centralizer (B : Set G) :=
    fun _ hc ↦ mem_centralizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hB) hc
  let C₀B := conjNormalSubgroup C₀ g
  let C₀CB := conjNormalSubgroupInCentralizer C₀ hC₀_le g
  have hFN_id : (normalizer (B : Set G)).restrictEnd F hNB = MonoidHom.id _ :=
    MonoidHom.ext fun m ↦ Subtype.ext (by
      rw [Subgroup.coe_restrictEnd_apply, MonoidHom.id_apply]
      exact mem_fixedSubgroup.mp (hNB_fix m.2))
  have hFC_id : (centralizer (B : Set G)).restrictEnd F hCB = MonoidHom.id _ :=
    MonoidHom.ext fun m ↦ Subtype.ext (by
      rw [Subgroup.coe_restrictEnd_apply, MonoidHom.id_apply]
      exact mem_fixedSubgroup.mp (hNB_fix (centralizer_le_normalizer (B : Set G) m.2)))
  have hC₀B_inv : ∀ x ∈ C₀B, ((normalizer (B : Set G)).restrictEnd F hNB) x ∈ C₀B := fun x hx ↦ by
    rwa [hFN_id]
  have hdesc_id : QuotientGroup.descendEnd C₀B ((normalizer (B : Set G)).restrictEnd F hNB)
      hC₀B_inv = MonoidHom.id _ := by
    refine MonoidHom.ext fun q ↦ ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [QuotientGroup.descendEnd_mk, hFN_id, MonoidHom.id_apply, MonoidHom.id_apply]
  have hfixN_top : fixedSubgroup ((normalizer (B : Set G)).restrictEnd F hNB) = ⊤ := by
    rw [hFN_id, fixedSubgroup_id]
  have hfixC_top : fixedSubgroup ((centralizer (B : Set G)).restrictEnd F hCB) = ⊤ := by
    rw [hFC_id, fixedSubgroup_id]
  let eNTop : ↥(fixedSubgroup ((normalizer (B : Set G)).restrictEnd F hNB)) ≃*
      ↥(normalizer (A : Set G)) :=
    ((MulEquiv.subgroupCongr hfixN_top).trans Subgroup.topEquiv).trans
      (normalizerConjMulEquiv A g).symm
  have hmapN : (C₀B.subgroupOf (fixedSubgroup ((normalizer (B : Set G)).restrictEnd F hNB))).map
      eNTop.toMonoidHom = C₀ := by
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨c, hc, hcy⟩, rfl⟩
      have hval : eNTop y = c := by
        apply Subtype.ext
        have hcy' : (y : G) = g * (c : G) * g⁻¹ := (congrArg Subtype.val hcy).symm
        change g⁻¹ * (y : G) * g = (c : G)
        rw [hcy']
        group
      exact hval ▸ hc
    · intro hx
      refine ⟨eNTop.symm x, ?_, eNTop.apply_symm_apply x⟩
      exact ⟨x, hx, Subtype.ext rfl⟩
  let eCTop : ↥(fixedSubgroup ((centralizer (B : Set G)).restrictEnd F hCB)) ≃*
      ↥(centralizer (A : Set G)) :=
    ((MulEquiv.subgroupCongr hfixC_top).trans Subgroup.topEquiv).trans
      (centralizerConjMulEquiv A g).symm
  have hmapC : (C₀CB.subgroupOf (fixedSubgroup ((centralizer (B : Set G)).restrictEnd F hCB))).map
      eCTop.toMonoidHom = normalSubgroupInCentralizer C₀ hC₀_le := by
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨c, hc, hcy⟩, rfl⟩
      have hval : eCTop y = c := by
        apply Subtype.ext
        have hcy' : (y : G) = g * (c : G) * g⁻¹ := (congrArg Subtype.val hcy).symm
        change g⁻¹ * (y : G) * g = (c : G)
        rw [hcy']
        group
      exact hval ▸ hc
    · intro hx
      refine ⟨eCTop.symm x, ?_, eCTop.apply_symm_apply x⟩
      exact ⟨x, hx, Subtype.ext rfl⟩
  exact ⟨g, hB, ⟨hC₀B_inv, hdesc_id⟩,
    ⟨QuotientGroup.congr _ _ eNTop hmapN⟩,
    ⟨QuotientGroup.congr _ _ eCTop hmapC⟩⟩

end TrivialQuotientAndH1

section Witnesses

/-- Positive witness for `Subgroup.exists_conj_normalizer_le_fixedSubgroup_of_subsingleton_H1` and
`Subgroup.exists_conj_quotient_iso_of_subsingleton_H1` on the nontrivial group
`Multiplicative (ZMod 3)` with inversion `invMonoidHom`: taking `A = ⊥`, its Lang map is
surjective, `normalizer A = centralizer A = ⊤`, and `C₀ = ⊤` satisfies `C₀_B = ⊤` while
`Subgroup.conjSubgroupFixedSubgroupMulEquiv` transfers `fixedSubgroup F`. -/
theorem exists_conj_quotient_iso_zmod_three_witness :
    let G := Multiplicative (ZMod 3)
    let F : G →* G := invMonoidHom
    let A : Subgroup G := ⊥
    Nontrivial G ∧
      Function.Surjective (MonoidHom.commutatorMap F) ∧
      A ≤ fixedSubgroup F ∧
      normalizer (A : Set G) = ⊤ ∧
      centralizer (A : Set G) = ⊤ := by
  intro G F A
  have hfpf : MonoidHom.FixedPointFree F := by
    have key : ∀ a : ZMod 3, -a = a → a = 0 := by decide
    intro g hg
    exact Multiplicative.toAdd.injective
      (key (Multiplicative.toAdd g) (congrArg Multiplicative.toAdd hg))
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    hfpf.commutatorMap_surjective, bot_le, ?_, ?_⟩
  · ext g
    rw [mem_normalizer_iff]
    simp [A]
  · ext g
    simp [A, mem_centralizer_iff]

end Witnesses

end Subgroup
