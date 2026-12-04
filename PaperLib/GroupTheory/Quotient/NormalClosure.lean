module

public import PaperLib.GroupTheory.Subgroup.NormalClosure

import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Joint Normal-Closure Quotients, Universal Descent, and Congruence Extension

Given two subgroups `H, K ≤ G` of a group `G`, quotients of `G` annihilating both `H` and `K`
factor canonically through the normal closure `Subgroup.jointNormalClosure H K` of `H ∪ K`. Dual
to collapsing two subgroups simultaneously is extending congruences from a single subgroup `H ≤ G`
to all of `G` without introducing new relations inside `H`, captured by the congruence extension
property `Subgroup.HasCongruenceExtension H`.

## Main declarations

- `Subgroup.jointNormalClosure`: the normal closure `normalClosure (H ⊔ K : Set G)` generated as a
  normal subgroup of `G` by `H` and `K`.
- `Subgroup.NormalClosureSupQuotient`, `Subgroup.normalClosureSupMk`: the quotient group
  `G ⧸ jointNormalClosure H K` and its canonical projection, with single-subgroup specialization
  `Subgroup.NormalClosureQuotient` and `Subgroup.normalClosureQuotientMk`.
- `Subgroup.normalClosureSupLift`, `Subgroup.normalClosureSupHomEquiv`: universal descent of group
  homomorphisms `ρ : G →* Q` satisfying `H ≤ ρ.ker` and `K ≤ ρ.ker`, and the induced equivalence.
- `Subgroup.normalClosureSupMap`: functoriality of `NormalClosureSupQuotient` along group
  homomorphisms `f : G₁ →* G₂` satisfying `H₁ ≤ H₂.comap f` and `K₁ ≤ K₂.comap f`.
- `Subgroup.normalClosureSupQuotientEquiv`, `Subgroup.normalClosureQuotientEquiv`: third-isomorphism
  group equivalences `(NormalClosureSupQuotient H K) ⧸ N.map (normalClosureSupMk H K) ≃* G ⧸ N` and
  `(NormalClosureQuotient H) ⧸ N.map (normalClosureQuotientMk H) ≃* G ⧸ N`.
- `Subgroup.quotientToNormalClosureQuotient`, `Subgroup.HasCongruenceExtension`: canonical map
  `H ⧸ N →* G ⧸ normalClosure (N.map H.subtype : Set G)` for `N ◁ H`, kernel and injectivity
  criteria, retract criterion `Subgroup.HasCongruenceExtension.of_retract`, isomorphism invariance,
  and proper nontrivial positive and negative witnesses in `DihedralGroup 4`.
-/

public section

namespace Subgroup

/-! ### Part 1: Joint Normal Closure and Universal Quotient Descent -/

section JointNormalClosure

variable {G : Type*} [Group G]

/-- The joint normal closure of `H, K ≤ G`, defined as `normalClosure (H ⊔ K : Set G)`. -/
def jointNormalClosure (H K : Subgroup G) : Subgroup G := normalClosure (H ⊔ K : Set G)

/-- Definitional unfolding of `Subgroup.jointNormalClosure`. -/
theorem jointNormalClosure_def (H K : Subgroup G) :
    jointNormalClosure H K = normalClosure (H ⊔ K : Set G) := by rfl

/-- The joint normal closure `jointNormalClosure H K` is a normal subgroup of `G`. -/
instance instNormalJointNormalClosure (H K : Subgroup G) : (jointNormalClosure H K).Normal :=
  normalClosure_normal

/-- Symmetry of `Subgroup.jointNormalClosure` in its two subgroup arguments. -/
theorem jointNormalClosure_comm (H K : Subgroup G) :
    jointNormalClosure H K = jointNormalClosure K H := by
  rw [jointNormalClosure_def, jointNormalClosure_def, sup_comm]

/-- The joint normal closure of `H` and `K` equals the join of their individual normal closures. -/
theorem jointNormalClosure_eq_sup (H K : Subgroup G) :
    jointNormalClosure H K = normalClosure (H : Set G) ⊔ normalClosure (K : Set G) :=
  normalClosure_union (H : Set G) (K : Set G)

/-- The left subgroup `H` is contained in `jointNormalClosure H K`. -/
theorem le_jointNormalClosure_left {H K : Subgroup G} : H ≤ jointNormalClosure H K := by
  rw [jointNormalClosure_eq_sup]; exact le_normalClosure.trans le_sup_left

/-- The right subgroup `K` is contained in `jointNormalClosure H K`. -/
theorem le_jointNormalClosure_right {H K : Subgroup G} : K ≤ jointNormalClosure H K := by
  rw [jointNormalClosure_eq_sup]; exact le_normalClosure.trans le_sup_right

/-- For any normal subgroup `N ◁ G`, `jointNormalClosure H K ≤ N` holds iff `H ≤ N` and `K ≤ N`. -/
@[simp, grind =]
theorem jointNormalClosure_le_iff {H K N : Subgroup G} [N.Normal] :
    jointNormalClosure H K ≤ N ↔ H ≤ N ∧ K ≤ N := by
  rw [jointNormalClosure_eq_sup, sup_le_iff, ← normalClosure_subset_iff, SetLike.coe_subset_coe,
    ← normalClosure_subset_iff, SetLike.coe_subset_coe]

/-- When `K = ⊥`, `jointNormalClosure H ⊥` reduces to `normalClosure (H : Set G)`. -/
@[simp, grind =]
theorem jointNormalClosure_bot_right (H : Subgroup G) :
    jointNormalClosure H ⊥ = normalClosure (H : Set G) := by
  rw [jointNormalClosure_eq_sup, normalClosure_eq_self (⊥ : Subgroup G), sup_bot_eq]

/-- When `H = ⊥`, `jointNormalClosure ⊥ K` reduces to `normalClosure (K : Set G)`. -/
@[simp, grind =]
theorem jointNormalClosure_bot_left (K : Subgroup G) :
    jointNormalClosure ⊥ K = normalClosure (K : Set G) := by
  rw [jointNormalClosure_comm, jointNormalClosure_bot_right]

/-- Idempotence on the diagonal: `jointNormalClosure H H` equals `normalClosure (H : Set G)`. -/
@[simp, grind =]
theorem jointNormalClosure_self (H : Subgroup G) :
    jointNormalClosure H H = normalClosure (H : Set G) := by
  rw [jointNormalClosure_eq_sup, sup_idem]

/-- The quotient group `G ⧸ jointNormalClosure H K` obtained by killing both `H` and `K`. -/
abbrev NormalClosureSupQuotient (H K : Subgroup G) : Type _ := G ⧸ jointNormalClosure H K

/-- Canonical quotient homomorphism `G →* NormalClosureSupQuotient H K`. -/
def normalClosureSupMk (H K : Subgroup G) : G →* NormalClosureSupQuotient H K :=
  QuotientGroup.mk' (jointNormalClosure H K)

/-- Definitional unfolding of `Subgroup.normalClosureSupMk`. -/
theorem normalClosureSupMk_def (H K : Subgroup G) :
    normalClosureSupMk H K = QuotientGroup.mk' (jointNormalClosure H K) := by rfl

/-- Applying `Subgroup.normalClosureSupMk H K` sends `g` to its coset in
`NormalClosureSupQuotient H K`. -/
@[simp, grind =]
theorem normalClosureSupMk_apply (H K : Subgroup G) (g : G) :
    normalClosureSupMk H K g = (g : NormalClosureSupQuotient H K) := by rfl

/-- The canonical projection `normalClosureSupMk H K` is surjective. -/
theorem normalClosureSupMk_surjective (H K : Subgroup G) :
    Function.Surjective (normalClosureSupMk H K) :=
  QuotientGroup.mk'_surjective (jointNormalClosure H K)

/-- The kernel of `normalClosureSupMk H K` is `jointNormalClosure H K`. -/
@[simp, grind =]
theorem normalClosureSupMk_ker (H K : Subgroup G) :
    (normalClosureSupMk H K).ker = jointNormalClosure H K :=
  QuotientGroup.ker_mk' (jointNormalClosure H K)

/-- Every element of `H` maps to `1` under `normalClosureSupMk H K`. -/
theorem normalClosureSupMk_eq_one_of_mem_left {H K : Subgroup G} {g : G} (hg : g ∈ H) :
    normalClosureSupMk H K g = 1 :=
  MonoidHom.mem_ker.mp (by rw [normalClosureSupMk_ker]; exact le_jointNormalClosure_left hg)

/-- Every element of `K` maps to `1` under `normalClosureSupMk H K`. -/
theorem normalClosureSupMk_eq_one_of_mem_right {H K : Subgroup G} {g : G} (hg : g ∈ K) :
    normalClosureSupMk H K g = 1 :=
  MonoidHom.mem_ker.mp (by rw [normalClosureSupMk_ker]; exact le_jointNormalClosure_right hg)

/-- Single-subgroup normal-closure quotient `NormalClosureSupQuotient H ⊥`. -/
abbrev NormalClosureQuotient (H : Subgroup G) : Type _ := NormalClosureSupQuotient H ⊥

/-- Canonical quotient homomorphism `G →* NormalClosureQuotient H`. -/
def normalClosureQuotientMk (H : Subgroup G) : G →* NormalClosureQuotient H :=
  normalClosureSupMk H ⊥

/-- Definitional unfolding of `Subgroup.normalClosureQuotientMk`. -/
theorem normalClosureQuotientMk_def (H : Subgroup G) :
    normalClosureQuotientMk H = normalClosureSupMk H ⊥ := by rfl

/-- Applying `Subgroup.normalClosureQuotientMk H` sends `g` to its coset in
`NormalClosureQuotient H`. -/
@[simp, grind =]
theorem normalClosureQuotientMk_apply (H : Subgroup G) (g : G) :
    normalClosureQuotientMk H g = (g : NormalClosureQuotient H) := by rfl

/-- The canonical projection `normalClosureQuotientMk H` is surjective. -/
theorem normalClosureQuotientMk_surjective (H : Subgroup G) :
    Function.Surjective (normalClosureQuotientMk H) :=
  normalClosureSupMk_surjective H ⊥

/-- The kernel of `normalClosureQuotientMk H` is `normalClosure (H : Set G)`. -/
@[simp, grind =]
theorem normalClosureQuotientMk_ker (H : Subgroup G) :
    (normalClosureQuotientMk H).ker = normalClosure (H : Set G) := by
  rw [normalClosureQuotientMk_def, normalClosureSupMk_ker, jointNormalClosure_bot_right]

end JointNormalClosure

section UniversalDescent

variable {G Q : Type*} [Group G] [Group Q]

/-- If `ρ : G →* Q` annihilates both `H` and `K`, then `jointNormalClosure H K ≤ ρ.ker`. -/
theorem jointNormalClosure_le_ker_of_le {H K : Subgroup G} {ρ : G →* Q}
    (hH : H ≤ ρ.ker) (hK : K ≤ ρ.ker) : jointNormalClosure H K ≤ ρ.ker :=
  jointNormalClosure_le_iff.mpr ⟨hH, hK⟩

/-- Universal descent of `ρ : G →* Q` satisfying `H ≤ ρ.ker` and `K ≤ ρ.ker` to
`NormalClosureSupQuotient H K →* Q`. -/
def normalClosureSupLift {H K : Subgroup G} (ρ : G →* Q) (hH : H ≤ ρ.ker) (hK : K ≤ ρ.ker) :
    NormalClosureSupQuotient H K →* Q :=
  QuotientGroup.lift (jointNormalClosure H K) ρ (jointNormalClosure_le_ker_of_le hH hK)

/-- Definitional unfolding of `Subgroup.normalClosureSupLift`. -/
theorem normalClosureSupLift_def {H K : Subgroup G} (ρ : G →* Q)
    (hH : H ≤ ρ.ker) (hK : K ≤ ρ.ker) : normalClosureSupLift ρ hH hK =
      QuotientGroup.lift (jointNormalClosure H K) ρ (jointNormalClosure_le_ker_of_le hH hK) := by
  rfl

/-- Evaluating `Subgroup.normalClosureSupLift ρ hH hK` on a coset `g` yields `ρ g`. -/
@[simp, grind =]
theorem normalClosureSupLift_mk {H K : Subgroup G} (ρ : G →* Q) (hH : H ≤ ρ.ker) (hK : K ≤ ρ.ker)
    (g : G) : normalClosureSupLift ρ hH hK (g : NormalClosureSupQuotient H K) = ρ g := by rfl

/-- Evaluating `Subgroup.normalClosureSupLift ρ hH hK` on `normalClosureSupMk H K g` yields
`ρ g`. -/
theorem normalClosureSupLift_supMk {H K : Subgroup G} (ρ : G →* Q) (hH : H ≤ ρ.ker)
    (hK : K ≤ ρ.ker) (g : G) :
    normalClosureSupLift ρ hH hK (normalClosureSupMk H K g) = ρ g := by rfl

/-- Uniqueness of universal descent out of `NormalClosureSupQuotient H K`. -/
theorem normalClosureSupLift_unique {H K : Subgroup G} {ρ : G →* Q} (hH : H ≤ ρ.ker)
    (hK : K ≤ ρ.ker) {φ : NormalClosureSupQuotient H K →* Q}
    (hφ : ∀ g : G, φ (normalClosureSupMk H K g) = ρ g) : φ = normalClosureSupLift ρ hH hK :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext hφ)

end UniversalDescent

section HomEquiv

variable {G : Type*} [Group G]

/-- Universal mapping bijection between `NormalClosureSupQuotient H K →* Q` and homomorphisms
`ρ : G →* Q` satisfying `H ≤ ρ.ker ∧ K ≤ ρ.ker`. -/
def normalClosureSupHomEquiv (Q : Type*) [Group Q] (H K : Subgroup G) :
    (NormalClosureSupQuotient H K →* Q) ≃ {ρ : G →* Q // H ≤ ρ.ker ∧ K ≤ ρ.ker} where
  toFun φ := ⟨φ.comp (normalClosureSupMk H K),
    ⟨fun _ hg ↦ MonoidHom.mem_ker.mpr (by
      rw [MonoidHom.comp_apply, normalClosureSupMk_eq_one_of_mem_left hg, map_one]),
     fun _ hg ↦ MonoidHom.mem_ker.mpr (by
      rw [MonoidHom.comp_apply, normalClosureSupMk_eq_one_of_mem_right hg, map_one])⟩⟩
  invFun ρ := normalClosureSupLift ρ.1 ρ.2.1 ρ.2.2
  left_inv φ := (normalClosureSupLift_unique _ _ fun _ ↦ rfl).symm
  right_inv _ := Subtype.ext rfl

/-- The underlying homomorphism of `Subgroup.normalClosureSupHomEquiv Q H K φ` is
`φ.comp (normalClosureSupMk H K)`. -/
@[simp, grind =]
theorem coe_normalClosureSupHomEquiv_apply (Q : Type*) [Group Q] (H K : Subgroup G)
    (φ : NormalClosureSupQuotient H K →* Q) :
    ((normalClosureSupHomEquiv Q H K φ : {ρ : G →* Q // H ≤ ρ.ker ∧ K ≤ ρ.ker}) : G →* Q) =
      φ.comp (normalClosureSupMk H K) := by rfl

/-- The inverse `(Subgroup.normalClosureSupHomEquiv Q H K).symm` sends `ρ` to
`normalClosureSupLift ρ.1 ρ.2.1 ρ.2.2`. -/
@[simp, grind =]
theorem normalClosureSupHomEquiv_symm_apply (Q : Type*) [Group Q] (H K : Subgroup G)
    (ρ : {ρ : G →* Q // H ≤ ρ.ker ∧ K ≤ ρ.ker}) :
    (normalClosureSupHomEquiv Q H K).symm ρ = normalClosureSupLift ρ.1 ρ.2.1 ρ.2.2 := by rfl

end HomEquiv

section Functoriality

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]

/-- Functorial descent of `f : G₁ →* G₂` satisfying `H₁ ≤ H₂.comap f` and `K₁ ≤ K₂.comap f`
between joint normal-closure quotients. -/
def normalClosureSupMap {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂} (f : G₁ →* G₂)
    (hH : H₁ ≤ H₂.comap f) (hK : K₁ ≤ K₂.comap f) :
    NormalClosureSupQuotient H₁ K₁ →* NormalClosureSupQuotient H₂ K₂ :=
  QuotientGroup.map (jointNormalClosure H₁ K₁) (jointNormalClosure H₂ K₂) f
    (jointNormalClosure_le_iff.mpr
      ⟨hH.trans (comap_mono le_jointNormalClosure_left),
       hK.trans (comap_mono le_jointNormalClosure_right)⟩)

/-- Definitional unfolding of `Subgroup.normalClosureSupMap`. -/
theorem normalClosureSupMap_def {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂} (f : G₁ →* G₂)
    (hH : H₁ ≤ H₂.comap f) (hK : K₁ ≤ K₂.comap f) : normalClosureSupMap f hH hK =
      QuotientGroup.map (jointNormalClosure H₁ K₁) (jointNormalClosure H₂ K₂) f
        (jointNormalClosure_le_iff.mpr
          ⟨hH.trans (comap_mono le_jointNormalClosure_left),
           hK.trans (comap_mono le_jointNormalClosure_right)⟩) := by rfl

/-- Evaluating `Subgroup.normalClosureSupMap f hH hK` on the coset of `g` yields the coset of
`f g`. -/
@[simp, grind =]
theorem normalClosureSupMap_mk {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂} (f : G₁ →* G₂)
    (hH : H₁ ≤ H₂.comap f) (hK : K₁ ≤ K₂.comap f) (g : G₁) :
    normalClosureSupMap f hH hK (g : NormalClosureSupQuotient H₁ K₁) =
      (f g : NormalClosureSupQuotient H₂ K₂) := by rfl

/-- Evaluating `Subgroup.normalClosureSupMap f hH hK` on `normalClosureSupMk H₁ K₁ g` yields
`normalClosureSupMk H₂ K₂ (f g)`. -/
theorem normalClosureSupMap_supMk {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂} (f : G₁ →* G₂)
    (hH : H₁ ≤ H₂.comap f) (hK : K₁ ≤ K₂.comap f) (g : G₁) :
    normalClosureSupMap f hH hK (normalClosureSupMk H₁ K₁ g) =
      normalClosureSupMk H₂ K₂ (f g) := by rfl

/-- Uniqueness of functorial descent `Subgroup.normalClosureSupMap`. -/
theorem normalClosureSupMap_unique {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂} {f : G₁ →* G₂}
    (hH : H₁ ≤ H₂.comap f) (hK : K₁ ≤ K₂.comap f)
    {φ : NormalClosureSupQuotient H₁ K₁ →* NormalClosureSupQuotient H₂ K₂}
    (hφ : ∀ g : G₁, φ (normalClosureSupMk H₁ K₁ g) = normalClosureSupMk H₂ K₂ (f g)) :
    φ = normalClosureSupMap f hH hK :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext hφ)

/-- Identity functoriality law for `Subgroup.normalClosureSupMap`. -/
@[simp, grind =]
theorem normalClosureSupMap_id {H K : Subgroup G₁}
    (hH : H ≤ H.comap (MonoidHom.id G₁)) (hK : K ≤ K.comap (MonoidHom.id G₁)) :
    normalClosureSupMap (MonoidHom.id G₁) hH hK = MonoidHom.id (NormalClosureSupQuotient H K) :=
  QuotientGroup.map_id _ _

/-- Composition functoriality law for `Subgroup.normalClosureSupMap`. -/
@[simp]
theorem normalClosureSupMap_comp {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂}
    {H₃ K₃ : Subgroup G₃} (f : G₁ →* G₂) (g : G₂ →* G₃) (hH₁ : H₁ ≤ H₂.comap f)
    (hK₁ : K₁ ≤ K₂.comap f) (hH₂ : H₂ ≤ H₃.comap g) (hK₂ : K₂ ≤ K₃.comap g) :
    (normalClosureSupMap g hH₂ hK₂).comp (normalClosureSupMap f hH₁ hK₁) =
      normalClosureSupMap (g.comp f)
        (hH₁.trans ((comap_mono hH₂).trans_eq (comap_comap H₃ g f)))
        (hK₁.trans ((comap_mono hK₂).trans_eq (comap_comap K₃ g f))) :=
  QuotientGroup.map_comp_map _ _ _ _ _ _ _

end Functoriality

section ThirdIsomorphism

variable {G : Type*} [Group G]

/-- The image of a normal subgroup `N ◁ G` in `NormalClosureSupQuotient H K` is normal. -/
instance instNormalMapNormalClosureSupMk (H K N : Subgroup G) [N.Normal] :
    (N.map (normalClosureSupMk H K)).Normal :=
  Normal.map inferInstance _ (normalClosureSupMk_surjective H K)

/-- Third-isomorphism group equivalence identifying the quotient of `NormalClosureSupQuotient H K`
by `N.map (normalClosureSupMk H K)` with `G ⧸ N` whenever `H ≤ N` and `K ≤ N`. -/
noncomputable def normalClosureSupQuotientEquiv (H K N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (hK : K ≤ N) :
    NormalClosureSupQuotient H K ⧸ N.map (normalClosureSupMk H K) ≃* G ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (by rw [normalClosureSupMk_def])).trans
    (QuotientGroup.quotientQuotientEquivQuotient (jointNormalClosure H K) N
      (jointNormalClosure_le_iff.mpr ⟨hH, hK⟩))

/-- Definitional unfolding of `Subgroup.normalClosureSupQuotientEquiv`. -/
theorem normalClosureSupQuotientEquiv_def (H K N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (hK : K ≤ N) : normalClosureSupQuotientEquiv H K N hH hK =
      (QuotientGroup.quotientMulEquivOfEq (by rw [normalClosureSupMk_def])).trans
        (QuotientGroup.quotientQuotientEquivQuotient (jointNormalClosure H K) N
          (jointNormalClosure_le_iff.mpr ⟨hH, hK⟩)) := by rfl

/-- Evaluating `Subgroup.normalClosureSupQuotientEquiv` on the iterated coset of `g` yields
`(g : G ⧸ N)`. -/
@[simp, grind =]
theorem normalClosureSupQuotientEquiv_apply_mk (H K N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (hK : K ≤ N) (g : G) :
    normalClosureSupQuotientEquiv H K N hH hK
      ((g : NormalClosureSupQuotient H K) :
        NormalClosureSupQuotient H K ⧸ N.map (normalClosureSupMk H K)) = (g : G ⧸ N) := by rfl

/-- Evaluating `Subgroup.normalClosureSupQuotientEquiv` on the coset of `normalClosureSupMk H K g`
yields `(g : G ⧸ N)`. -/
theorem normalClosureSupQuotientEquiv_apply_supMk (H K N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (hK : K ≤ N) (g : G) :
    normalClosureSupQuotientEquiv H K N hH hK
      (normalClosureSupMk H K g :
        NormalClosureSupQuotient H K ⧸ N.map (normalClosureSupMk H K)) = (g : G ⧸ N) := by rfl

/-- Evaluating `(Subgroup.normalClosureSupQuotientEquiv H K N hH hK).symm` on `(g : G ⧸ N)` yields
the iterated coset of `g`. -/
@[simp, grind =]
theorem normalClosureSupQuotientEquiv_symm_apply_mk (H K N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (hK : K ≤ N) (g : G) :
    (normalClosureSupQuotientEquiv H K N hH hK).symm (g : G ⧸ N) =
      ((g : NormalClosureSupQuotient H K) :
        NormalClosureSupQuotient H K ⧸ N.map (normalClosureSupMk H K)) := by rfl

/-- The image of a normal subgroup `N ◁ G` in `NormalClosureQuotient H` is normal. -/
instance instNormalMapNormalClosureQuotientMk (H N : Subgroup G) [N.Normal] :
    (N.map (normalClosureQuotientMk H)).Normal :=
  Normal.map inferInstance _ (normalClosureQuotientMk_surjective H)

/-- Single-subgroup third-isomorphism group equivalence identifying the quotient of
`NormalClosureQuotient H` by `N.map (normalClosureQuotientMk H)` with `G ⧸ N` when `H ≤ N`. -/
noncomputable def normalClosureQuotientEquiv (H N : Subgroup G) [N.Normal] (hH : H ≤ N) :
    NormalClosureQuotient H ⧸ N.map (normalClosureQuotientMk H) ≃* G ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (by rw [normalClosureQuotientMk_def])).trans
    (normalClosureSupQuotientEquiv H ⊥ N hH bot_le)

/-- Definitional unfolding of `Subgroup.normalClosureQuotientEquiv`. -/
theorem normalClosureQuotientEquiv_def (H N : Subgroup G) [N.Normal] (hH : H ≤ N) :
    normalClosureQuotientEquiv H N hH =
      (QuotientGroup.quotientMulEquivOfEq (by rw [normalClosureQuotientMk_def])).trans
        (normalClosureSupQuotientEquiv H ⊥ N hH bot_le) := by rfl

/-- Evaluating `Subgroup.normalClosureQuotientEquiv` on the iterated coset of `g` yields
`(g : G ⧸ N)`. -/
@[simp, grind =]
theorem normalClosureQuotientEquiv_apply_mk (H N : Subgroup G) [N.Normal] (hH : H ≤ N) (g : G) :
    normalClosureQuotientEquiv H N hH
      ((g : NormalClosureQuotient H) :
        NormalClosureQuotient H ⧸ N.map (normalClosureQuotientMk H)) = (g : G ⧸ N) := by rfl

/-- Evaluating `Subgroup.normalClosureQuotientEquiv` on the coset of `normalClosureQuotientMk H g`
yields `(g : G ⧸ N)`. -/
theorem normalClosureQuotientEquiv_apply_quotientMk (H N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (g : G) :
    normalClosureQuotientEquiv H N hH
      (normalClosureQuotientMk H g :
        NormalClosureQuotient H ⧸ N.map (normalClosureQuotientMk H)) = (g : G ⧸ N) := by rfl

/-- Evaluating `(Subgroup.normalClosureQuotientEquiv H N hH).symm` on `(g : G ⧸ N)` yields the
iterated coset of `g`. -/
@[simp, grind =]
theorem normalClosureQuotientEquiv_symm_apply_mk (H N : Subgroup G) [N.Normal]
    (hH : H ≤ N) (g : G) :
    (normalClosureQuotientEquiv H N hH).symm (g : G ⧸ N) =
      ((g : NormalClosureQuotient H) :
        NormalClosureQuotient H ⧸ N.map (normalClosureQuotientMk H)) := by rfl

end ThirdIsomorphism

section PermFinThreeWitness

/-- In `Equiv.Perm (Fin 3)`, the cyclic subgroup generated by `(0 1)(1 2)` is nontrivial. -/
theorem zpowers_threeCycle_perm_fin_three_ne_bot :
    zpowers (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ ⊥ :=
  zpowers_eq_bot.not.mpr (by decide)

/-- In `Equiv.Perm (Fin 3)`, the normal-closure quotient of `zpowers ((0 1)(1 2))` is nontrivial.
-/
theorem nontrivial_normalClosureQuotient_perm_threeCycle :
    Nontrivial (NormalClosureQuotient (zpowers (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2))) := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc : c ∈ Equiv.Perm.sign.ker := by decide
  let φ := normalClosureSupLift Equiv.Perm.sign (zpowers_le.mpr hc) bot_le
  refine ⟨(Equiv.swap (0 : Fin 3) 1 : NormalClosureQuotient (zpowers c)), 1, fun h ↦ ?_⟩
  have hsign := congrArg φ h
  rw [normalClosureSupLift_mk, map_one] at hsign
  exact absurd hsign (by decide)

end PermFinThreeWitness

/-! ### Part 2: Subgroup Congruence Extension Property -/

section CongruenceExtension

variable {G : Type*} [Group G]

/-- Canonical homomorphism `H ⧸ N →* G ⧸ normalClosure (N.map H.subtype : Set G)` induced by the
subgroup inclusion `H.subtype : H →* G` for any normal subgroup `N ◁ H`. -/
def quotientToNormalClosureQuotient (H : Subgroup G) (N : Subgroup H) [N.Normal] :
    H ⧸ N →* G ⧸ normalClosure (Subtype.val '' (N : Set H)) :=
  QuotientGroup.map N (normalClosure (N.map H.subtype : Set G)) H.subtype
    ((le_comap_map H.subtype N).trans (comap_mono le_normalClosure))

/-- Definitional unfolding of `Subgroup.quotientToNormalClosureQuotient`. -/
theorem quotientToNormalClosureQuotient_def (H : Subgroup G) (N : Subgroup H) [N.Normal] :
    H.quotientToNormalClosureQuotient N =
      QuotientGroup.map N (normalClosure (N.map H.subtype : Set G)) H.subtype
        ((le_comap_map H.subtype N).trans (comap_mono le_normalClosure)) := by rfl

/-- Evaluating `H.quotientToNormalClosureQuotient N` on the coset of `x : H` yields the coset of
`(x : G)`. -/
@[simp, grind =]
theorem quotientToNormalClosureQuotient_mk (H : Subgroup G) (N : Subgroup H) [N.Normal] (x : H) :
    H.quotientToNormalClosureQuotient N (x : H ⧸ N) =
      ((x : G) : G ⧸ normalClosure (N.map H.subtype : Set G)) := by rfl

/-- The kernel of `H.quotientToNormalClosureQuotient N` is the image in `H ⧸ N` of the preimage
`(normalClosure (N.map H.subtype : Set G)).comap H.subtype`. -/
theorem ker_quotientToNormalClosureQuotient (H : Subgroup G) (N : Subgroup H) [N.Normal] :
    (H.quotientToNormalClosureQuotient N).ker =
      ((normalClosure (N.map H.subtype : Set G)).comap H.subtype).map (QuotientGroup.mk' N) :=
  QuotientGroup.ker_map N (normalClosure (N.map H.subtype : Set G)) H.subtype
    ((le_comap_map H.subtype N).trans (comap_mono le_normalClosure))

/-- `H.quotientToNormalClosureQuotient N` is injective if and only if
`(normalClosure (N.map H.subtype : Set G)).comap H.subtype = N`. -/
@[simp, grind =]
theorem injective_quotientToNormalClosureQuotient_iff (H : Subgroup G) (N : Subgroup H) [N.Normal] :
    Function.Injective (H.quotientToNormalClosureQuotient N) ↔
      (normalClosure (N.map H.subtype : Set G)).comap H.subtype = N := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_quotientToNormalClosureQuotient, map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact ⟨fun h ↦ le_antisymm h ((le_comap_map H.subtype N).trans (comap_mono le_normalClosure)),
    fun h ↦ h.le⟩

/-- A subgroup `H ≤ G` has the congruence extension property if for every normal subgroup `N ◁ H`,
`(normalClosure (N.map H.subtype : Set G)).comap H.subtype = N`. -/
class HasCongruenceExtension (H : Subgroup G) : Prop where
  /-- Every normal subgroup of `H` is the preimage in `H` of its ambient normal closure in `G`. -/
  comap_normalClosure_eq (N : Subgroup H) [N.Normal] :
    (normalClosure (N.map H.subtype : Set G)).comap H.subtype = N

/-- Unfolding characterization of `Subgroup.HasCongruenceExtension`. -/
theorem hasCongruenceExtension_iff {H : Subgroup G} :
    H.HasCongruenceExtension ↔ ∀ (N : Subgroup H) [N.Normal],
      (normalClosure (N.map H.subtype : Set G)).comap H.subtype = N :=
  ⟨fun h N _ ↦ @HasCongruenceExtension.comap_normalClosure_eq _ _ H h N _, fun h ↦ ⟨h⟩⟩

/-- `H ≤ G` has the congruence extension property iff `H.quotientToNormalClosureQuotient N` is
injective for every normal subgroup `N ◁ H`. -/
theorem hasCongruenceExtension_iff_forall_injective {H : Subgroup G} :
    H.HasCongruenceExtension ↔
      ∀ (N : Subgroup H) [N.Normal], Function.Injective (H.quotientToNormalClosureQuotient N) := by
  simp_rw [hasCongruenceExtension_iff, injective_quotientToNormalClosureQuotient_iff]

/-- If `H ≤ G` has the congruence extension property, then `H.quotientToNormalClosureQuotient N` is
injective for every normal subgroup `N ◁ H`. -/
theorem HasCongruenceExtension.injective_quotientToNormalClosureQuotient {H : Subgroup G}
    (hH : H.HasCongruenceExtension) (N : Subgroup H) [N.Normal] :
    Function.Injective (H.quotientToNormalClosureQuotient N) :=
  (injective_quotientToNormalClosureQuotient_iff H N).mpr (hH.comap_normalClosure_eq N)

/-- Every retract of `G` has the congruence extension property in `G`. -/
theorem HasCongruenceExtension.of_retract {H : Subgroup G} (r : G →* H)
    (hr : ∀ x : H, r x = x) : H.HasCongruenceExtension where
  comap_normalClosure_eq N _ := by
    refine le_antisymm ?_ ((le_comap_map H.subtype N).trans (comap_mono le_normalClosure))
    have hle : normalClosure (N.map H.subtype : Set G) ≤ N.comap r :=
      normalClosure_le_normal fun g hg ↦ by
        rcases mem_map.mp hg with ⟨x, hx, rfl⟩
        exact SetLike.mem_coe.mpr (mem_comap.mpr (by rw [coe_subtype, hr x]; exact hx))
    intro x hx
    have hrx : r (H.subtype x) ∈ N := mem_comap.mp (hle hx)
    rwa [coe_subtype, hr x] at hrx

/-- The trivial subgroup `⊥ ≤ G` has the congruence extension property in `G`. -/
instance instHasCongruenceExtensionBot : (⊥ : Subgroup G).HasCongruenceExtension :=
  HasCongruenceExtension.of_retract 1 fun _ ↦ Subsingleton.elim _ _

/-- The whole group `⊤ ≤ G` has the congruence extension property in `G`. -/
instance instHasCongruenceExtensionTop : (⊤ : Subgroup G).HasCongruenceExtension :=
  HasCongruenceExtension.of_retract Subgroup.topEquiv.symm.toMonoidHom fun ⟨_, _⟩ ↦ rfl

/-- Transport of the congruence extension property across a group isomorphism `e : G ≃* G'`. -/
theorem HasCongruenceExtension.map_mulEquiv {G' : Type*} [Group G'] {H : Subgroup G}
    (hH : H.HasCongruenceExtension) (e : G ≃* G') :
    (H.map (e : G →* G')).HasCongruenceExtension where
  comap_normalClosure_eq N' _ := by
    let eH : H ≃* H.map (e : G →* G') := e.subgroupMap H
    let N : Subgroup H := N'.comap (eH : H →* H.map (e : G →* G'))
    have hN : N.Normal := inferInstance
    have himg : (e : G →* G') '' (N.map H.subtype : Set G) =
        (N'.map (H.map (e : G →* G')).subtype : Set G') := by
      ext y; constructor
      · rintro ⟨_, hx, rfl⟩; rcases mem_map.mp hx with ⟨x, hxN, rfl⟩
        exact mem_map.mpr ⟨eH x, hxN, rfl⟩
      · intro hy; rcases mem_map.mp hy with ⟨⟨y, hyH⟩, hyN', rfl⟩
        rcases mem_map.mp hyH with ⟨x, hxH, rfl⟩
        exact ⟨x, mem_map.mpr ⟨⟨x, hxH⟩, hyN', rfl⟩, rfl⟩
    have hnc : (normalClosure (N.map H.subtype : Set G)).map (e : G →* G') =
        normalClosure (N'.map (H.map (e : G →* G')).subtype : Set G') := by
      rw [map_normalClosure _ (e : G →* G') e.surjective, himg]
    ext y; rcases eH.surjective y with ⟨x, rfl⟩
    change (e : G →* G') x ∈ normalClosure _ ↔ eH x ∈ N'
    rw [← hnc, mem_map_iff_mem e.injective]
    exact SetLike.ext_iff.mp (@HasCongruenceExtension.comap_normalClosure_eq _ _ H hH N hN) x

/-- Isomorphism invariance of `Subgroup.HasCongruenceExtension` along `e : G ≃* G'`. -/
@[simp, grind =]
theorem hasCongruenceExtension_map_mulEquiv_iff {G' : Type*} [Group G'] {H : Subgroup G}
    (e : G ≃* G') :
    (H.map (e : G →* G')).HasCongruenceExtension ↔ H.HasCongruenceExtension := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  rwa [map_map, ← MulEquiv.toMonoidHom_trans, MulEquiv.self_trans_symm,
    MulEquiv.toMonoidHom_refl, map_id] at h'

end CongruenceExtension

section DihedralFourWitnesses

/-- In `DihedralGroup 4`, the reflection subgroup `zpowers (DihedralGroup.sr 0)` is nontrivial. -/
theorem zpowers_sr_zero_dihedralFour_ne_bot : zpowers (DihedralGroup.sr (0 : ZMod 4)) ≠ ⊥ :=
  zpowers_ne_bot.mpr (TauCeti.dihedralSr_ne_one 0)

/-- In `DihedralGroup 4`, the reflection subgroup `zpowers (DihedralGroup.sr 0)` is proper. -/
theorem zpowers_sr_zero_dihedralFour_ne_top : zpowers (DihedralGroup.sr (0 : ZMod 4)) ≠ ⊤ :=
  TauCeti.zpowers_dihedralSr_ne_top (by decide) 0

/-- In `DihedralGroup 4`, `zpowers (DihedralGroup.sr 0)` satisfies `HasCongruenceExtension`. -/
theorem hasCongruenceExtension_zpowers_sr_zero_dihedralFour :
    (zpowers (DihedralGroup.sr (0 : ZMod 4))).HasCongruenceExtension := by
  let K : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
  let sK : K := ⟨DihedralGroup.sr 0, mem_zpowers _⟩
  let ret : DihedralGroup 4 →* K :=
    { toFun := fun g ↦ match g with | .r _ => 1 | .sr _ => sK
      map_one' := rfl
      map_mul' := by rintro (i | i) (j | j) <;> apply Subtype.ext <;> simp [sK] }
  refine HasCongruenceExtension.of_retract ret fun x ↦ ?_
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp x.2 with hx | hx
  · exact Subtype.ext (by rw [hx, map_one, OneMemClass.coe_one])
  · exact Subtype.ext (by rw [show x = sK from Subtype.ext hx]; rfl)

/-- In `DihedralGroup 4`, the Klein four-subgroup generated by `r 2` and `sr 0` is nontrivial. -/
theorem closure_r_two_sr_zero_dihedralFour_ne_bot :
    closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) ≠ ⊥ := fun hbot ↦
  TauCeti.dihedralSr_ne_one (0 : ZMod 4) (mem_bot.mp (hbot ▸ subset_closure (by simp)))

/-- In `DihedralGroup 4`, the Klein four-subgroup generated by `r 2` and `sr 0` is proper. -/
theorem closure_r_two_sr_zero_dihedralFour_ne_top :
    closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) ≠ ⊤ := by
  intro htop
  have hmem : DihedralGroup.r (1 : ZMod 4) ∈
      closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) :=
    htop ▸ mem_top _
  rw [Subgroup.mem_closure_r_two_sr_zero_dihedralFour_iff] at hmem
  revert hmem; decide

/-- In `DihedralGroup 4`, the normal Klein four-subgroup generated by `r 2` and `sr 0` fails
`HasCongruenceExtension`. -/
theorem not_hasCongruenceExtension_closure_r_two_sr_zero_dihedralFour :
    ¬ (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} :
        Set (DihedralGroup 4))).HasCongruenceExtension := by
  intro hce
  let V : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  let s₀ : V := ⟨DihedralGroup.sr 0, subset_closure (by simp)⟩
  let s₂ : V := ⟨DihedralGroup.sr 2,
    (Subgroup.mem_closure_r_two_sr_zero_dihedralFour_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let N : Subgroup V := zpowers s₀
  have hVcomm : ∀ a b : V, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩; apply Subtype.ext; simp only [coe_mul]
    rw [Subgroup.mem_closure_r_two_sr_zero_dihedralFour_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hN : N.Normal :=
    { conj_mem := fun n hn g ↦ by rw [hVcomm g n, mul_inv_cancel_right]; exact hn }
  have hs₂_notMem : s₂ ∉ N := by
    intro hm
    have hm' : DihedralGroup.sr (2 : ZMod 4) ∈ zpowers (DihedralGroup.sr (0 : ZMod 4)) := by
      rcases mem_zpowers_iff.mp hm with ⟨k, hk⟩
      exact mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hm' with h | h <;> exact absurd h (by decide)
  have hs₀_nc : DihedralGroup.sr (0 : ZMod 4) ∈
      normalClosure (N.map V.subtype : Set (DihedralGroup 4)) :=
    subset_normalClosure (mem_map.mpr ⟨s₀, mem_zpowers s₀, rfl⟩)
  have hconj : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ =
      DihedralGroup.sr 2 := by decide
  have hs₂_nc : s₂ ∈ (normalClosure (N.map V.subtype : Set (DihedralGroup 4))).comap V.subtype := by
    change DihedralGroup.sr (2 : ZMod 4) ∈ normalClosure (N.map V.subtype : Set (DihedralGroup 4))
    rw [← hconj]; exact normalClosure_normal.conj_mem _ hs₀_nc (DihedralGroup.r 1)
  rw [@HasCongruenceExtension.comap_normalClosure_eq _ _ V hce N hN] at hs₂_nc
  exact hs₂_notMem hs₂_nc

/-- In `DihedralGroup 4`, there exists a proper nontrivial subgroup satisfying
`HasCongruenceExtension`. -/
theorem exists_proper_nontrivial_hasCongruenceExtension_dihedralFour :
    ∃ H : Subgroup (DihedralGroup 4), H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.HasCongruenceExtension :=
  ⟨zpowers (DihedralGroup.sr 0), zpowers_sr_zero_dihedralFour_ne_bot,
    zpowers_sr_zero_dihedralFour_ne_top, hasCongruenceExtension_zpowers_sr_zero_dihedralFour⟩

/-- In `DihedralGroup 4`, there exists a proper nontrivial normal subgroup failing
`HasCongruenceExtension`. -/
theorem exists_proper_nontrivial_normal_not_hasCongruenceExtension_dihedralFour :
    ∃ H : Subgroup (DihedralGroup 4), H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧ ¬ H.HasCongruenceExtension :=
  ⟨closure {DihedralGroup.r 2, DihedralGroup.sr 0}, normal_closure_r_two_sr_zero_dihedralFour,
    closure_r_two_sr_zero_dihedralFour_ne_bot, closure_r_two_sr_zero_dihedralFour_ne_top,
    not_hasCongruenceExtension_closure_r_two_sr_zero_dihedralFour⟩

end DihedralFourWitnesses

end Subgroup

end
