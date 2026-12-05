module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Crossed Homomorphisms, Semidirect Sections, and Cocycle Gluing on Amalgamated Products

Under standard Lean axioms, this module develops inhomogeneous low-degree group cohomology
(`InvariantsH0`, `OneCocycle`, `OneCoboundary`, `CohomologyH1`), its `k`-linear equivalence with
Mathlib's `groupCohomology.H0` and `groupCohomology.H1`, the universal bijection between crossed
homomorphisms and semidirect product sections (`oneCocycleEquivSemidirectSection`), and unique
gluing of 1-cocycles on amalgamated free products (`amalgam_cocycle_glue`), illustrated on concrete
classical amalgams (`ℤ * ℤ` and Serre's presentation `ℤ/4ℤ *_{ℤ/2ℤ} ℤ/6ℤ` of `SL₂(ℤ)`).

## Canonical references

- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics (Chapter I, §4.2 and Chapter II,
  §2.8).
- K. S. Brown (1982), *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer
  (Chapter II, §7 and Chapter IV, §2).
- K. A. Ribet (1990), *On modular representations of Gal(Q̄/Q) arising from modular forms*,
  Invent. Math. 100, 431–476.
-/

@[expose] public section

namespace ModularityLifting.IharaCongruence.SemidirectCocycle

universe u

/-! ### 1. Degree-0 Invariants, Crossed Homomorphisms, and Degree-1 Cohomology -/

/-- The `k`-submodule `M^G` of `G`-invariant elements `{ m : M | ∀ g : G, g • m = m }`. -/
def InvariantsH0 (k G M : Type*) [CommRing k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] : Submodule k M where
  carrier := { m : M | ∀ g : G, g • m = m }
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  smul_mem' r {a} ha g := by rw [smul_comm, ha g]

/-- A crossed homomorphism (inhomogeneous 1-cocycle) `c : G → M` for a `k`-linear `G`-module `M`,
satisfying `c (g * h) = c g + g • c h` for all `g, h : G`. -/
structure OneCocycle (k G M : Type*) [CommRing k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] where
  /-- Underlying function `G → M` of the 1-cocycle. -/
  toFun : G → M
  /-- The 1-cocycle identity `c (g * h) = c g + g • c h`. -/
  map_mul_cocycle' : ∀ g h : G, toFun (g * h) = toFun g + g • toFun h

section InvariantsLemmas

variable {k G M : Type*} [CommRing k] [Group G] [AddCommGroup M]
  [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

@[simp]
theorem mem_invariantsH0_iff (m : M) :
    m ∈ InvariantsH0 k G M ↔ ∀ g : G, g • m = m :=
  Iff.rfl

theorem invariantsH0_eq_top_of_trivial (htriv : ∀ (g : G) (m : M), g • m = m) :
    InvariantsH0 k G M = ⊤ := by
  ext m
  simp only [mem_invariantsH0_iff, Submodule.mem_top, iff_true]
  exact fun g => htriv g m

end InvariantsLemmas

namespace OneCocycle

section BasicAPI

variable {k G M : Type*} [CommRing k] [Group G] [AddCommGroup M]
  [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

instance instFunLike : FunLike (OneCocycle k G M) G M :=
  ⟨OneCocycle.toFun, fun c₁ c₂ h => by
    cases c₁
    cases c₂
    congr⟩

@[simp]
theorem coe_mk (f : G → M) (hf : ∀ g h : G, f (g * h) = f g + g • f h) :
    ⇑(OneCocycle.mk (k := k) f hf) = f :=
  rfl

@[ext]
theorem ext {c₁ c₂ : OneCocycle k G M} (h : ∀ g : G, c₁ g = c₂ g) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp]
theorem map_mul_cocycle (c : OneCocycle k G M) (g h : G) :
    c (g * h) = c g + g • c h :=
  c.map_mul_cocycle' g h

@[simp]
theorem map_one (c : OneCocycle k G M) : c 1 = 0 := by
  have h := c.map_mul_cocycle 1 1
  rw [mul_one, one_smul] at h
  exact right_eq_add.mp h

theorem smul_map_inv (c : OneCocycle k G M) (g : G) :
    g • c g⁻¹ = -c g := by
  have h := c.map_mul_cocycle g g⁻¹
  rw [mul_inv_cancel, map_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem map_inv (c : OneCocycle k G M) (g : G) :
    c g⁻¹ = -(g⁻¹ • c g) := by
  have h := c.map_mul_cocycle g⁻¹ g
  rw [inv_mul_cancel, map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

instance instZero : Zero (OneCocycle k G M) :=
  ⟨⟨fun _ => 0, fun g _ => by rw [smul_zero, add_zero]⟩⟩

instance instAdd : Add (OneCocycle k G M) :=
  ⟨fun c₁ c₂ => ⟨fun g => c₁ g + c₂ g, fun g h => by
    rw [c₁.map_mul_cocycle, c₂.map_mul_cocycle, smul_add]
    abel⟩⟩

instance instNeg : Neg (OneCocycle k G M) :=
  ⟨fun c => ⟨fun g => -c g, fun g h => by
    rw [c.map_mul_cocycle, smul_neg]
    abel⟩⟩

instance instSub : Sub (OneCocycle k G M) :=
  ⟨fun c₁ c₂ => ⟨fun g => c₁ g - c₂ g, fun g h => by
    rw [c₁.map_mul_cocycle, c₂.map_mul_cocycle, smul_sub]
    abel⟩⟩

instance instSMulNat : SMul ℕ (OneCocycle k G M) :=
  ⟨fun n c => ⟨fun g => n • c g, fun g h => by
    rw [c.map_mul_cocycle, smul_add, smul_comm]⟩⟩

instance instSMulInt : SMul ℤ (OneCocycle k G M) :=
  ⟨fun n c => ⟨fun g => n • c g, fun g h => by
    rw [c.map_mul_cocycle, smul_add, smul_comm]⟩⟩

instance instSMulRing : SMul k (OneCocycle k G M) :=
  ⟨fun r c => ⟨fun g => r • c g, fun g h => by
    rw [c.map_mul_cocycle, smul_add, ← smul_comm]⟩⟩

@[simp]
theorem zero_apply (g : G) : (0 : OneCocycle k G M) g = 0 := rfl

@[simp]
theorem add_apply (c₁ c₂ : OneCocycle k G M) (g : G) : (c₁ + c₂) g = c₁ g + c₂ g := rfl

@[simp]
theorem neg_apply (c : OneCocycle k G M) (g : G) : (-c) g = -c g := rfl

@[simp]
theorem sub_apply (c₁ c₂ : OneCocycle k G M) (g : G) : (c₁ - c₂) g = c₁ g - c₂ g := rfl

@[simp]
theorem smul_apply (r : k) (c : OneCocycle k G M) (g : G) : (r • c) g = r • c g := rfl

instance instAddCommGroup : AddCommGroup (OneCocycle k G M) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule : Module k (OneCocycle k G M) :=
  Function.Injective.module k
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ => rfl }
    DFunLike.coe_injective (fun _ _ => rfl)

/-- The subgroup `{ g : G | c g = 0 }` on which a 1-cocycle `c` vanishes. -/
def kerSubgroup (c : OneCocycle k G M) : Subgroup G where
  carrier := { g : G | c g = 0 }
  mul_mem' {g h} hg hh := by
    change c (g * h) = 0
    rw [c.map_mul_cocycle, hg, hh, smul_zero, add_zero]
  one_mem' := c.map_one
  inv_mem' {g} hg := by
    change c g⁻¹ = 0
    rw [c.map_inv, hg, smul_zero, neg_zero]

@[simp]
theorem mem_kerSubgroup_iff (c : OneCocycle k G M) (g : G) :
    g ∈ c.kerSubgroup ↔ c g = 0 :=
  Iff.rfl

end BasicAPI

end OneCocycle

/-- The principal derivation (`0`-th coboundary differential) `m ↦ (g ↦ g • m - m)` as a
`k`-linear map `M →ₗ[k] OneCocycle k G M`. -/
def coboundaryOf (k G M : Type*) [CommRing k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] :
    M →ₗ[k] OneCocycle k G M where
  toFun m :=
    { toFun := fun g => g • m - m
      map_mul_cocycle' := fun g h => by
        rw [mul_smul, smul_sub]
        abel }
  map_add' m₁ m₂ := by
    ext g
    simp only [OneCocycle.coe_mk, OneCocycle.add_apply, smul_add]
    abel
  map_smul' r m := by
    ext g
    simp only [OneCocycle.coe_mk, RingHom.id_apply, OneCocycle.smul_apply, smul_sub, smul_comm]

/-- The `k`-submodule `B¹(G, M)` of 1-coboundaries inside `OneCocycle k G M`. -/
def OneCoboundary (k G M : Type*) [CommRing k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] :
    Submodule k (OneCocycle k G M) :=
  LinearMap.range (coboundaryOf k G M)

/-- The degree-1 group cohomology `H¹(G, M) := OneCocycle k G M ⧸ OneCoboundary k G M`. -/
abbrev CohomologyH1 (k G M : Type*) [CommRing k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] : Type _ :=
  OneCocycle k G M ⧸ OneCoboundary k G M

section CoboundaryLemmas

variable {k G M : Type*} [CommRing k] [Group G] [AddCommGroup M]
  [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

@[simp]
theorem coboundaryOf_apply (m : M) (g : G) :
    coboundaryOf k G M m g = g • m - m :=
  rfl

theorem ker_coboundaryOf_eq_invariantsH0 :
    LinearMap.ker (coboundaryOf k G M) = InvariantsH0 k G M := by
  ext m
  simp only [LinearMap.mem_ker, OneCocycle.ext_iff, coboundaryOf_apply, OneCocycle.zero_apply,
    sub_eq_zero, mem_invariantsH0_iff]

@[simp]
theorem mem_oneCoboundary_iff (c : OneCocycle k G M) :
    c ∈ OneCoboundary k G M ↔ ∃ m : M, coboundaryOf k G M m = c :=
  Iff.rfl

theorem coboundaryOf_mem_oneCoboundary (m : M) :
    coboundaryOf k G M m ∈ OneCoboundary k G M :=
  ⟨m, rfl⟩

theorem oneCoboundary_eq_bot_of_trivial (htriv : ∀ (g : G) (m : M), g • m = m) :
    OneCoboundary k G M = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro c ⟨m, rfl⟩
  ext g
  simp only [coboundaryOf_apply, htriv g m, sub_self, OneCocycle.zero_apply]

/-- The canonical `k`-linear cohomology class projection `Z¹(G, M) →ₗ[k] H¹(G, M)`. -/
def mkH1 : OneCocycle k G M →ₗ[k] CohomologyH1 k G M :=
  (OneCoboundary k G M).mkQ

theorem mkH1_surjective : Function.Surjective (mkH1 (k := k) (G := G) (M := M)) :=
  Submodule.mkQ_surjective (OneCoboundary k G M)

@[simp]
theorem mkH1_eq_zero_iff (c : OneCocycle k G M) :
    mkH1 c = 0 ↔ c ∈ OneCoboundary k G M :=
  Submodule.Quotient.mk_eq_zero (OneCoboundary k G M)

@[simp]
theorem mkH1_coboundaryOf (m : M) :
    mkH1 (coboundaryOf k G M m) = 0 :=
  (mkH1_eq_zero_iff (coboundaryOf k G M m)).mpr ⟨m, rfl⟩

end CoboundaryLemmas

/-! ### 2. Functorial Restriction, `groupCohomology.H1` Bridge, and Semidirect Sections -/

/-- Compatibility of scalar actions of `H` and `G` on `M` along a group homomorphism `f : H →* G`,
requiring `(f h) • m = h • m` for all `h : H` and `m : M`. -/
class CompatibleAction {H G : Type*} (M : Type*) [Group H] [Group G]
    [SMul H M] [SMul G M] (f : H →* G) : Prop where
  /-- Scalar multiplication through `f` agrees with the direct action of `H`. -/
  map_smul_compat : ∀ (h : H) (m : M), f h • m = h • m

instance compatibleAction_id {G M : Type*} [Group G] [SMul G M] :
    CompatibleAction M (MonoidHom.id G) :=
  ⟨fun _ _ => rfl⟩

instance compatibleAction_subtype {G M : Type*} [Group G] [MulAction G M] (H : Subgroup G) :
    CompatibleAction M H.subtype :=
  ⟨fun _ _ => rfl⟩

instance compatibleAction_inclusion {G M : Type*} [Group G] [MulAction G M]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) :
    CompatibleAction M (Subgroup.inclusion hle) :=
  ⟨fun _ _ => rfl⟩

theorem CompatibleAction.comp {K H G M : Type*} [Group K] [Group H] [Group G]
    [SMul K M] [SMul H M] [SMul G M] {f : K →* H} {g : H →* G}
    (hf : CompatibleAction M f) (hg : CompatibleAction M g) :
    CompatibleAction M (g.comp f) :=
  ⟨fun x m => by rw [MonoidHom.comp_apply, hg.map_smul_compat, hf.map_smul_compat]⟩

section FunctorialRestriction

variable {k H G M : Type*} [CommRing k] [Group H] [Group G]
  [AddCommGroup M] [Module k M] [DistribMulAction H M] [SMulCommClass H k M]
  [DistribMulAction G M] [SMulCommClass G k M]

/-- Functorial restriction of `G`-invariants along a compatible homomorphism `f : H →* G`. -/
def resInvariantsH0 (f : H →* G) [CompatibleAction M f] :
    InvariantsH0 k G M →ₗ[k] InvariantsH0 k H M where
  toFun m := ⟨m.1, fun h => by rw [← CompatibleAction.map_smul_compat (f := f), m.2 (f h)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_resInvariantsH0 (f : H →* G) [CompatibleAction M f] (m : InvariantsH0 k G M) :
    (resInvariantsH0 f m : M) = m.1 :=
  rfl

/-- Functorial restriction of 1-cocycles along a compatible homomorphism `f : H →* G`. -/
def resCocycle (f : H →* G) [CompatibleAction M f] :
    OneCocycle k G M →ₗ[k] OneCocycle k H M where
  toFun c :=
    { toFun := fun h => c (f h)
      map_mul_cocycle' := fun h₁ h₂ => by
        rw [map_mul, c.map_mul_cocycle, CompatibleAction.map_smul_compat (f := f)] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem resCocycle_apply (f : H →* G) [CompatibleAction M f] (c : OneCocycle k G M) (h : H) :
    resCocycle f c h = c (f h) :=
  rfl

@[simp]
theorem resCocycle_coboundaryOf (f : H →* G) [CompatibleAction M f] (m : M) :
    resCocycle f (coboundaryOf k G M m) = coboundaryOf k H M m := by
  ext h
  simp only [resCocycle_apply, coboundaryOf_apply, CompatibleAction.map_smul_compat (f := f)]

/-- Functorial restriction on degree-1 group cohomology `H¹(G, M) →ₗ[k] H¹(H, M)` along a
compatible homomorphism `f : H →* G`. -/
def resH1 (f : H →* G) [CompatibleAction M f] :
    CohomologyH1 k G M →ₗ[k] CohomologyH1 k H M :=
  Submodule.mapQ (OneCoboundary k G M) (OneCoboundary k H M) (resCocycle f) (by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, (resCocycle_coboundaryOf (k := k) f m).symm⟩)

@[simp]
theorem resH1_mkH1 (f : H →* G) [CompatibleAction M f] (c : OneCocycle k G M) :
    resH1 f (mkH1 c) = mkH1 (resCocycle f c) :=
  rfl

/-- `k`-linear equivalence on `H¹` induced by a compatible group isomorphism `e : H ≃* G`. -/
def resH1LinearEquivOfMulEquiv (e : H ≃* G) [he : CompatibleAction M e.toMonoidHom] :
    CohomologyH1 k G M ≃ₗ[k] CohomologyH1 k H M := by
  have _ : CompatibleAction M e.symm.toMonoidHom :=
    ⟨fun g m => by
      have h := he.map_smul_compat (e.symm g) m
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        MulEquiv.apply_symm_apply] at h
      exact h.symm⟩
  refine LinearEquiv.ofLinearMap (resH1 e.toMonoidHom) (resH1 e.symm.toMonoidHom) ?_ ?_
  · ext c
    change mkH1 (resCocycle e.toMonoidHom (resCocycle e.symm.toMonoidHom c)) = mkH1 c
    congr 1
    ext h
    simp only [resCocycle_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.symm_apply_apply]
  · ext c
    change mkH1 (resCocycle e.symm.toMonoidHom (resCocycle e.toMonoidHom c)) = mkH1 c
    congr 1
    ext g
    simp only [resCocycle_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.apply_symm_apply]

end FunctorialRestriction

@[simp]
theorem resH1_id {k G M : Type*} [CommRing k] [Group G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M] :
    resH1 (k := k) (M := M) (MonoidHom.id G) = LinearMap.id := by
  ext c
  rfl

theorem resH1_comp {k K H G M : Type*} [CommRing k] [Group K] [Group H] [Group G]
    [AddCommGroup M] [Module k M] [DistribMulAction K M] [SMulCommClass K k M]
    [DistribMulAction H M] [SMulCommClass H k M] [DistribMulAction G M] [SMulCommClass G k M]
    (f : K →* H) (g : H →* G) [hf : CompatibleAction M f] [hg : CompatibleAction M g] :
    let _ : CompatibleAction M (g.comp f) := hf.comp hg
    (resH1 (k := k) (M := M) f).comp (resH1 g) = resH1 (g.comp f) := by
  let _ : CompatibleAction M (g.comp f) := hf.comp hg
  ext c
  rfl

section MathlibGroupCohomologyBridge

variable (k G M : Type u) [CommRing k] [Group G] [AddCommGroup M]
  [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- Canonical `k`-linear equivalence between `OneCocycle k G M` and Mathlib's
`groupCohomology.cocycles₁ (Rep.ofDistribMulAction k G M)`. -/
def oneCocycleLinearEquivCocycles₁ :
    OneCocycle k G M ≃ₗ[k] groupCohomology.cocycles₁ (Rep.ofDistribMulAction k G M) where
  toFun c :=
    groupCohomology.cocyclesOfIsCocycle₁ (k := k) (G := G) (A := M) (f := ⇑c)
      (fun g h => (c.map_mul_cocycle g h).trans (add_comm _ _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    { toFun := f.1
      map_mul_cocycle' := fun g h => by
        have hf :=
          groupCohomology.isCocycle₁_of_mem_cocycles₁ (k := k) (G := G) (A := M) f.1 f.2 g h
        exact hf.trans (add_comm _ _) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `k`-linear equivalence between `InvariantsH0 k G M` and Mathlib's
`groupCohomology.H0 (Rep.ofDistribMulAction k G M)`. -/
noncomputable def invariantsH0LinearEquivGroupCohomologyH0 :
    InvariantsH0 k G M ≃ₗ[k] groupCohomology.H0 (Rep.ofDistribMulAction k G M) :=
  let A := Rep.ofDistribMulAction k G M
  let invEquiv : InvariantsH0 k G M ≃ₗ[k] ↥A.ρ.invariants :=
    { toFun := fun m => ⟨m.1, m.2⟩
      invFun := fun m => ⟨m.1, m.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  invEquiv.trans (groupCohomology.H0Iso A).symm.toLinearEquiv

/-- Canonical `k`-linear equivalence between `CohomologyH1 k G M` and Mathlib's
`groupCohomology.H1 (Rep.ofDistribMulAction k G M)`. -/
noncomputable def cohomologyH1LinearEquivGroupCohomologyH1 :
    CohomologyH1 k G M ≃ₗ[k] groupCohomology.H1 (Rep.ofDistribMulAction k G M) := by
  let A := Rep.ofDistribMulAction k G M
  let πMap : OneCocycle k G M →ₗ[k] groupCohomology.H1 A :=
    (groupCohomology.H1π A).hom.comp (oneCocycleLinearEquivCocycles₁ k G M).toLinearMap
  have hker : OneCoboundary k G M = LinearMap.ker πMap := by
    ext c
    simp only [LinearMap.mem_ker, πMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change c ∈ OneCoboundary k G M ↔
      groupCohomology.H1π A (oneCocycleLinearEquivCocycles₁ k G M c) = 0
    rw [groupCohomology.H1π_eq_zero_iff]
    constructor
    · rintro ⟨m, rfl⟩
      exact (groupCohomology.coboundariesOfIsCoboundary₁ (k := k) (G := G) (A := M)
        ⟨m, fun _ => rfl⟩).2
    · intro hc
      change ⇑c ∈ groupCohomology.coboundaries₁ (Rep.ofDistribMulAction k G M) at hc
      obtain ⟨m, hm⟩ :=
        groupCohomology.isCoboundary₁_of_mem_coboundaries₁ (k := k) (G := G) (A := M) (⇑c) hc
      exact ⟨m, OneCocycle.ext hm⟩
  have hsurj : Function.Surjective πMap := by
    intro y
    refine groupCohomology.H1_induction_on y (fun x => ?_)
    refine ⟨(oneCocycleLinearEquivCocycles₁ k G M).symm x, ?_⟩
    simp only [πMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact (Submodule.quotEquivOfEq (OneCoboundary k G M) (LinearMap.ker πMap) hker).trans
    (πMap.quotKerEquivOfSurjective hsurj)

end MathlibGroupCohomologyBridge

/-- The semidirect product group `G ⋉ M` with multiplication
`(g₁, m₁) * (g₂, m₂) = (g₁ * g₂, m₁ + g₁ • m₂)`. -/
@[ext]
structure SemidirectGroup (G M : Type*) where
  /-- Group coordinate in `G`. -/
  fst : G
  /-- Module coordinate in `M`. -/
  snd : M

namespace SemidirectGroup

section OneLemmas

variable {G M : Type*} [One G] [Zero M]

instance instOne : One (SemidirectGroup G M) := ⟨⟨1, 0⟩⟩

@[simp] theorem one_fst : (1 : SemidirectGroup G M).fst = 1 := rfl

@[simp] theorem one_snd : (1 : SemidirectGroup G M).snd = 0 := rfl

end OneLemmas

section GroupStructure

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

instance instMul : Mul (SemidirectGroup G M) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.snd + x.fst • y.snd⟩⟩

instance instInv : Inv (SemidirectGroup G M) :=
  ⟨fun x => ⟨x.fst⁻¹, -(x.fst⁻¹ • x.snd)⟩⟩

@[simp] theorem mul_fst (x y : SemidirectGroup G M) : (x * y).fst = x.fst * y.fst := rfl

@[simp] theorem mul_snd (x y : SemidirectGroup G M) : (x * y).snd = x.snd + x.fst • y.snd := rfl

@[simp] theorem inv_fst (x : SemidirectGroup G M) : x⁻¹.fst = x.fst⁻¹ := rfl

@[simp] theorem inv_snd (x : SemidirectGroup G M) : x⁻¹.snd = -(x.fst⁻¹ • x.snd) := rfl

instance instGroup : Group (SemidirectGroup G M) where
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.fst y.fst z.fst
    · simp only [mul_snd, mul_fst, smul_add, mul_smul, add_assoc]
  one_mul x := by
    ext
    · exact one_mul x.fst
    · simp only [mul_snd, one_fst, one_snd, one_smul, zero_add]
  mul_one x := by
    ext
    · exact mul_one x.fst
    · simp only [mul_snd, one_snd, smul_zero, add_zero]
  inv_mul_cancel x := by
    ext
    · exact inv_mul_cancel x.fst
    · simp only [mul_snd, inv_fst, inv_snd, neg_add_cancel, one_snd]

/-- Functoriality `SemidirectGroup H M →* SemidirectGroup G M` along a compatible homomorphism
`f : H →* G`. -/
def mapLeft {H : Type*} [Group H] [DistribMulAction H M]
    (f : H →* G) [CompatibleAction M f] :
    SemidirectGroup H M →* SemidirectGroup G M where
  toFun x := ⟨f x.fst, x.snd⟩
  map_one' := by
    ext
    · exact map_one f
    · rfl
  map_mul' x y := by
    ext
    · exact map_mul f x.fst y.fst
    · simp only [mul_snd, CompatibleAction.map_smul_compat (f := f)]

@[simp]
theorem mapLeft_fst {H : Type*} [Group H] [DistribMulAction H M]
    (f : H →* G) [CompatibleAction M f] (x : SemidirectGroup H M) :
    (mapLeft f x).fst = f x.fst :=
  rfl

@[simp]
theorem mapLeft_snd {H : Type*} [Group H] [DistribMulAction H M]
    (f : H →* G) [CompatibleAction M f] (x : SemidirectGroup H M) :
    (mapLeft f x).snd = x.snd :=
  rfl

end GroupStructure

/-- The first-coordinate group homomorphism `SemidirectGroup G M →* G`. -/
def fstHom (G M : Type*) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    SemidirectGroup G M →* G where
  toFun := SemidirectGroup.fst
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem fstHom_apply {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (x : SemidirectGroup G M) : fstHom G M x = x.fst :=
  rfl

end SemidirectGroup

/-- Universal bijection between 1-cocycles `OneCocycle k G M` and group-homomorphic sections
`s : G →* SemidirectGroup G M` satisfying `(SemidirectGroup.fstHom G M).comp s = MonoidHom.id G`. -/
def oneCocycleEquivSemidirectSection (k G M : Type*) [CommRing k] [Group G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M] :
    OneCocycle k G M ≃
      { s : G →* SemidirectGroup G M //
        (SemidirectGroup.fstHom G M).comp s = MonoidHom.id G } where
  toFun c :=
    ⟨{ toFun := fun g => ⟨g, c g⟩
       map_one' := by
         ext
         · rfl
         · exact c.map_one
       map_mul' := fun g h => by
         ext
         · rfl
         · exact c.map_mul_cocycle g h },
     by
       ext g
       rfl⟩
  invFun s :=
    { toFun := fun g => (s.1 g).snd
      map_mul_cocycle' := fun g h => by
        have hmul := congrArg SemidirectGroup.snd (s.1.map_mul g h)
        have hfst : (s.1 g).fst = g := DFunLike.congr_fun s.2 g
        simp only [SemidirectGroup.mul_snd, hfst] at hmul
        exact hmul }
  left_inv c := by
    ext g
    rfl
  right_inv s := by
    ext g
    · exact (DFunLike.congr_fun s.2 g).symm
    · rfl

@[simp]
theorem oneCocycleEquivSemidirectSection_apply_snd {k G M : Type*} [CommRing k] [Group G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (c : OneCocycle k G M) (g : G) :
    ((oneCocycleEquivSemidirectSection k G M c).1 g).snd = c g :=
  rfl

/-! ### 3. Two-Factor Families and Cocycle Gluing on `Monoid.PushoutI` -/

/-- Two-factor type family indexed by `Bool` (`false ↦ G₀`, `true ↦ G₁`), providing clean
instance synthesis on binary amalgamated free products `G₀ *_{H₀} G₁`. -/
def TwoFactorFamily (G₀ G₁ : Type u) (b : Bool) : Type u :=
  Bool.casesOn b G₀ G₁

/-- Group structure on each factor of `TwoFactorFamily`. -/
instance instGroupTwoFactorFamily {G₀ G₁ : Type u} [i₀ : Group G₀] [i₁ : Group G₁] (b : Bool) :
    Group (TwoFactorFamily G₀ G₁ b) :=
  Bool.casesOn b i₀ i₁

theorem compatibleAction_pushoutBase {H₀ M : Type*} {G : Bool → Type*} [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M]
    [DistribMulAction H₀ M] [∀ b, DistribMulAction (G b) M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)]
    [∀ b, CompatibleAction M (φ b)] :
    CompatibleAction M (Monoid.PushoutI.base φ) where
  map_smul_compat h m := by
    rw [← Monoid.PushoutI.of_apply_eq_base φ false h,
      CompatibleAction.map_smul_compat (f := Monoid.PushoutI.of (φ := φ) false),
      CompatibleAction.map_smul_compat (f := φ false)]

section AmalgamGluing

variable {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
  {φ : ∀ b : Bool, H₀ →* G b} [AddCommGroup M] [Module k M]
  [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
  [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
  [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
  [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)]
  [∀ b, CompatibleAction M (φ b)]

/-- **Cocycle Gluing on Amalgamated Free Products**: any pair of 1-cocycles `c₀` on `G false` and
`c₁` on `G true` whose restrictions to `H₀` agree glues to a **unique** 1-cocycle on
`Monoid.PushoutI φ`. -/
theorem amalgam_cocycle_glue
    (c₀ : OneCocycle k (G false) M) (c₁ : OneCocycle k (G true) M)
    (hagree : resCocycle (φ false) c₀ = resCocycle (φ true) c₁) :
    ∃! c : OneCocycle k (Monoid.PushoutI φ) M,
      resCocycle (Monoid.PushoutI.of (φ := φ) false) c = c₀ ∧
        resCocycle (Monoid.PushoutI.of (φ := φ) true) c = c₁ := by
  let _ : CompatibleAction M (Monoid.PushoutI.base φ) := compatibleAction_pushoutBase φ
  let f : ∀ b : Bool, G b →* SemidirectGroup (Monoid.PushoutI φ) M := fun b =>
    match b with
    | false =>
      (SemidirectGroup.mapLeft (Monoid.PushoutI.of (φ := φ) false)).comp
        (oneCocycleEquivSemidirectSection k (G false) M c₀).1
    | true =>
      (SemidirectGroup.mapLeft (Monoid.PushoutI.of (φ := φ) true)).comp
        (oneCocycleEquivSemidirectSection k (G true) M c₁).1
  let kBase : H₀ →* SemidirectGroup (Monoid.PushoutI φ) M :=
    (SemidirectGroup.mapLeft (Monoid.PushoutI.base φ)).comp
      (oneCocycleEquivSemidirectSection k H₀ M (resCocycle (φ false) c₀)).1
  have hf : ∀ b : Bool, (f b).comp (φ b) = kBase := by
    intro b
    cases b
    · ext h
      · exact Monoid.PushoutI.of_apply_eq_base φ false h
      · rfl
    · ext h
      · exact Monoid.PushoutI.of_apply_eq_base φ true h
      · change c₁ (φ true h) = c₀ (φ false h)
        exact (DFunLike.congr_fun hagree h).symm
  let S : Monoid.PushoutI φ →* SemidirectGroup (Monoid.PushoutI φ) M :=
    Monoid.PushoutI.lift f kBase hf
  have hSfst :
      (SemidirectGroup.fstHom (Monoid.PushoutI φ) M).comp S =
        MonoidHom.id (Monoid.PushoutI φ) := by
    refine Monoid.PushoutI.hom_ext_nonempty (fun b => ?_)
    ext g
    cases b
    · simp only [MonoidHom.comp_apply, S, Monoid.PushoutI.lift_of, f, SemidirectGroup.fstHom_apply,
        SemidirectGroup.mapLeft_fst, MonoidHom.id_apply]
      rfl
    · simp only [MonoidHom.comp_apply, S, Monoid.PushoutI.lift_of, f, SemidirectGroup.fstHom_apply,
        SemidirectGroup.mapLeft_fst, MonoidHom.id_apply]
      rfl
  let c : OneCocycle k (Monoid.PushoutI φ) M :=
    (oneCocycleEquivSemidirectSection k (Monoid.PushoutI φ) M).symm ⟨S, hSfst⟩
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · ext g₀
    change (S (Monoid.PushoutI.of false g₀)).snd = c₀ g₀
    rw [Monoid.PushoutI.lift_of]
    rfl
  · ext g₁
    change (S (Monoid.PushoutI.of true g₁)).snd = c₁ g₁
    rw [Monoid.PushoutI.lift_of]
    rfl
  · rintro c' ⟨hc₀, hc₁⟩
    apply (oneCocycleEquivSemidirectSection k (Monoid.PushoutI φ) M).injective
    ext1
    refine Monoid.PushoutI.hom_ext_nonempty (fun b => ?_)
    ext g
    · cases b
      · change Monoid.PushoutI.of false g = (S (Monoid.PushoutI.of false g)).fst
        rw [Monoid.PushoutI.lift_of]
        rfl
      · change Monoid.PushoutI.of true g = (S (Monoid.PushoutI.of true g)).fst
        rw [Monoid.PushoutI.lift_of]
        rfl
    · cases b
      · change c' (Monoid.PushoutI.of false g) = (S (Monoid.PushoutI.of false g)).snd
        rw [Monoid.PushoutI.lift_of, ← resCocycle_apply, hc₀]
        rfl
      · change c' (Monoid.PushoutI.of true g) = (S (Monoid.PushoutI.of true g)).snd
        rw [Monoid.PushoutI.lift_of, ← resCocycle_apply, hc₁]
        rfl

end AmalgamGluing

/-! ### 4. Concrete Module Carriers and Amalgam Cocycle Witnesses (`ℤ * ℤ` and `SL₂(ℤ)`) -/

/-- Canonical trivial-action module wrapper equipping any additive group `M` with the trivial
action `g • m = m` of every group `G`, avoiding orphan instances on upstream types. -/
@[ext]
structure TrivialActionModule (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M
  deriving DecidableEq

namespace TrivialActionModule

instance instZero {M : Type*} [Zero M] : Zero (TrivialActionModule M) := ⟨⟨0⟩⟩

instance instAdd {M : Type*} [Add M] : Add (TrivialActionModule M) := ⟨fun x y => ⟨x.val + y.val⟩⟩

instance instNeg {M : Type*} [Neg M] : Neg (TrivialActionModule M) := ⟨fun x => ⟨-x.val⟩⟩

instance instSub {M : Type*} [Sub M] : Sub (TrivialActionModule M) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance instSMulNat {M : Type*} [AddCommGroup M] : SMul ℕ (TrivialActionModule M) :=
  ⟨fun n x => ⟨n • x.val⟩⟩

instance instSMulInt {M : Type*} [AddCommGroup M] : SMul ℤ (TrivialActionModule M) :=
  ⟨fun n x => ⟨n • x.val⟩⟩

instance instAddCommGroup {M : Type*} [AddCommGroup M] :
    AddCommGroup (TrivialActionModule M) :=
  Function.Injective.addCommGroup val (fun _ _ h => TrivialActionModule.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instSMulRing {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] :
    SMul k (TrivialActionModule M) :=
  ⟨fun r x => ⟨r • x.val⟩⟩

instance instModule {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] :
    Module k (TrivialActionModule M) :=
  Function.Injective.module k
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => TrivialActionModule.ext h) (fun _ _ => rfl)

instance instDistribMulAction (G : Type*) {M : Type*} [Group G] [AddCommGroup M] :
    DistribMulAction G (TrivialActionModule M) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance instSMulCommClass (G k : Type*) {M : Type*} [Group G] [CommRing k]
    [AddCommGroup M] [Module k M] :
    SMulCommClass G k (TrivialActionModule M) :=
  ⟨fun _ _ _ => rfl⟩

instance instCompatibleAction {H G M : Type*} [Group H] [Group G] [AddCommGroup M] (f : H →* G) :
    CompatibleAction (TrivialActionModule M) f :=
  ⟨fun _ _ => rfl⟩

@[simp]
theorem zero_val {M : Type*} [Zero M] : (0 : TrivialActionModule M).val = 0 := rfl

@[simp]
theorem add_val {M : Type*} [Add M] (x y : TrivialActionModule M) :
    (x + y).val = x.val + y.val := rfl

@[simp]
theorem trivial_smul {G M : Type*} [Group G] [AddCommGroup M] (g : G) (x : TrivialActionModule M) :
    g • x = x :=
  rfl

end TrivialActionModule

/-- Diagram `1 → ℤ` (`b = false`) and `1 → ℤ` (`b = true`) defining the free group `ℤ * ℤ`. -/
def freeGroupTwoDiagram : ∀ _ : Bool, Unit →* Multiplicative ℤ := fun _ => 1

/-- The free product `ℤ * ℤ` realized as `Monoid.PushoutI freeGroupTwoDiagram`. -/
abbrev FreeGroupTwo : Type := Monoid.PushoutI freeGroupTwoDiagram

/-- Standard generator cocycle `Multiplicative ℤ → TrivialActionModule ℤ` sending `ofAdd n ↦ n`. -/
def intIdCocycle : OneCocycle ℤ (Multiplicative ℤ) (TrivialActionModule ℤ) where
  toFun x := ⟨Multiplicative.toAdd x⟩
  map_mul_cocycle' x y := TrivialActionModule.ext (toAdd_mul x y)

theorem freeGroupTwo_intIdCocycle_agree :
    resCocycle (freeGroupTwoDiagram false) intIdCocycle =
      resCocycle (freeGroupTwoDiagram true) (0 : OneCocycle ℤ (Multiplicative ℤ) _) := by
  ext u
  cases u
  rfl

/-- First-factor projection cocycle on `ℤ * ℤ` constructed via `amalgam_cocycle_glue`. -/
noncomputable def freeGroupTwoFstCocycle :
    OneCocycle ℤ FreeGroupTwo (TrivialActionModule ℤ) :=
  (amalgam_cocycle_glue (φ := freeGroupTwoDiagram) intIdCocycle 0
    freeGroupTwo_intIdCocycle_agree).choose

@[simp]
theorem resCocycle_of_false_freeGroupTwoFstCocycle :
    resCocycle (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) false) freeGroupTwoFstCocycle =
      intIdCocycle :=
  (amalgam_cocycle_glue (φ := freeGroupTwoDiagram) intIdCocycle 0
    freeGroupTwo_intIdCocycle_agree).choose_spec.1.1

theorem mkH1_freeGroupTwoFstCocycle_ne_zero :
    mkH1 freeGroupTwoFstCocycle ≠ 0 := by
  intro hzero
  rw [mkH1_eq_zero_iff, oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul,
    Submodule.mem_bot] at hzero
  have hres := congrArg (fun c => (c (Multiplicative.ofAdd 1)).val)
    resCocycle_of_false_freeGroupTwoFstCocycle
  rw [hzero, map_zero] at hres
  exact zero_ne_one hres

/-- Concrete amalgam diagram `ℤ/2ℤ ↪ ℤ/4ℤ` and `ℤ/2ℤ ↪ ℤ/6ℤ` realizing `SL₂(ℤ)` as
`ℤ/4ℤ *_{ℤ/2ℤ} ℤ/6ℤ` (Serre, *Trees*, Chapter I, §4.2). -/
def modularAmalgamDiagram :
    ∀ b : Bool, Multiplicative (ZMod 2) →*
      TwoFactorFamily (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b
  | false =>
    (AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 2 => (2 : ZMod 4) * (ZMod.val x : ZMod 4)
        map_zero' := by decide
        map_add' := by decide } :
      Multiplicative (ZMod 2) →* Multiplicative (ZMod 4))
  | true =>
    (AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 2 => (3 : ZMod 6) * (ZMod.val x : ZMod 6)
        map_zero' := by decide
        map_add' := by decide } :
      Multiplicative (ZMod 2) →* Multiplicative (ZMod 6))

/-- Serre's amalgamated product `ℤ/4ℤ *_{ℤ/2ℤ} ℤ/6ℤ` modeling `SL₂(ℤ)`. -/
abbrev ModularAmalgam : Type :=
  Monoid.PushoutI modularAmalgamDiagram

/-- Explicit 1-cocycle on `ℤ/4ℤ` into `ℤ/12ℤ` sending `1 mod 4 ↦ 3 mod 12`. -/
def zmodFourToTwelveCocycle :
    OneCocycle (ZMod 12)
      (TwoFactorFamily (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) false)
      (TrivialActionModule (ZMod 12)) where
  toFun x :=
    let x' : Multiplicative (ZMod 4) := x
    ⟨(3 : ZMod 12) * (ZMod.val (Multiplicative.toAdd x') : ZMod 12)⟩
  map_mul_cocycle' g h := by
    let g' : Multiplicative (ZMod 4) := g
    let h' : Multiplicative (ZMod 4) := h
    have hmul : ∀ a b : Multiplicative (ZMod 4),
        (⟨(3 : ZMod 12) * (ZMod.val (Multiplicative.toAdd (a * b)) : ZMod 12)⟩ :
          TrivialActionModule (ZMod 12)) =
        ⟨(3 : ZMod 12) * (ZMod.val (Multiplicative.toAdd a) : ZMod 12)⟩ +
          ⟨(3 : ZMod 12) * (ZMod.val (Multiplicative.toAdd b) : ZMod 12)⟩ := by decide
    exact (hmul g' h').trans (by rw [TrivialActionModule.trivial_smul])

/-- Explicit 1-cocycle on `ℤ/6ℤ` into `ℤ/12ℤ` sending `1 mod 6 ↦ 10 mod 12`. -/
def zmodSixToTwelveCocycle :
    OneCocycle (ZMod 12)
      (TwoFactorFamily (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) true)
      (TrivialActionModule (ZMod 12)) where
  toFun x :=
    let x' : Multiplicative (ZMod 6) := x
    ⟨(10 : ZMod 12) * (ZMod.val (Multiplicative.toAdd x') : ZMod 12)⟩
  map_mul_cocycle' g h := by
    let g' : Multiplicative (ZMod 6) := g
    let h' : Multiplicative (ZMod 6) := h
    have hmul : ∀ a b : Multiplicative (ZMod 6),
        (⟨(10 : ZMod 12) * (ZMod.val (Multiplicative.toAdd (a * b)) : ZMod 12)⟩ :
          TrivialActionModule (ZMod 12)) =
        ⟨(10 : ZMod 12) * (ZMod.val (Multiplicative.toAdd a) : ZMod 12)⟩ +
          ⟨(10 : ZMod 12) * (ZMod.val (Multiplicative.toAdd b) : ZMod 12)⟩ := by decide
    exact (hmul g' h').trans (by rw [TrivialActionModule.trivial_smul])

theorem modularAmalgam_cocycles_agree :
    resCocycle (modularAmalgamDiagram false) zmodFourToTwelveCocycle =
      resCocycle (modularAmalgamDiagram true) zmodSixToTwelveCocycle := by
  have hfin : ∀ x : Multiplicative (ZMod 2),
      (zmodFourToTwelveCocycle (modularAmalgamDiagram false x)).val =
        (zmodSixToTwelveCocycle (modularAmalgamDiagram true x)).val := by
    decide
  ext x
  exact hfin x

/-- Glued abelianization 1-cocycle on `ModularAmalgam = ℤ/4ℤ *_{ℤ/2ℤ} ℤ/6ℤ` valued in `ℤ/12ℤ`
(witnessing `H¹(SL₂(ℤ), ℤ/12ℤ) ≠ 0` with nontrivial amalgamating base `H₀ = ℤ/2ℤ`). -/
noncomputable def modularAmalgamAbCocycle :
    OneCocycle (ZMod 12) ModularAmalgam (TrivialActionModule (ZMod 12)) :=
  (amalgam_cocycle_glue (k := ZMod 12) (M := TrivialActionModule (ZMod 12))
    (G := TwoFactorFamily (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
    (φ := modularAmalgamDiagram) zmodFourToTwelveCocycle zmodSixToTwelveCocycle
    modularAmalgam_cocycles_agree).choose

theorem resCocycle_of_false_modularAmalgamAbCocycle :
    resCocycle (Monoid.PushoutI.of (φ := modularAmalgamDiagram) false) modularAmalgamAbCocycle =
      zmodFourToTwelveCocycle :=
  (amalgam_cocycle_glue (k := ZMod 12) (M := TrivialActionModule (ZMod 12))
    (G := TwoFactorFamily (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
    (φ := modularAmalgamDiagram) zmodFourToTwelveCocycle zmodSixToTwelveCocycle
    modularAmalgam_cocycles_agree).choose_spec.1.1

theorem mkH1_modularAmalgamAbCocycle_ne_zero :
    mkH1 modularAmalgamAbCocycle ≠ 0 := by
  intro hzero
  rw [mkH1_eq_zero_iff, oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul,
    Submodule.mem_bot] at hzero
  let x₁ : TwoFactorFamily (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) false :=
    (Multiplicative.ofAdd (1 : ZMod 4) : Multiplicative (ZMod 4))
  have hres := congrArg (fun c => (c x₁).val) resCocycle_of_false_modularAmalgamAbCocycle
  rw [hzero, map_zero, OneCocycle.zero_apply, TrivialActionModule.zero_val] at hres
  have h3 : (0 : ZMod 12) ≠ (zmodFourToTwelveCocycle x₁).val := by decide
  exact h3 hres

/-- Sign character `Multiplicative ℤ →* (ZMod 3)ˣ` sending `ofAdd n ↦ (-1)^n`. -/
def signCharZMod3 : Multiplicative ℤ →* (ZMod 3)ˣ where
  toFun x := (-1 : (ZMod 3)ˣ) ^ Multiplicative.toAdd x
  map_one' := zpow_zero (-1 : (ZMod 3)ˣ)
  map_mul' x y := by rw [toAdd_mul, zpow_add]

theorem freeGroupTwoSignChar_compat (b : Bool) :
    signCharZMod3.comp (freeGroupTwoDiagram b) = (1 : Unit →* (ZMod 3)ˣ) := by
  refine MonoidHom.ext (fun u => ?_)
  cases u
  exact map_one signCharZMod3

/-- Sign character on `FreeGroupTwo = ℤ * ℤ` sending both generators to `-1 ∈ (ZMod 3)ˣ`. -/
def freeGroupTwoSignChar : FreeGroupTwo →* (ZMod 3)ˣ :=
  Monoid.PushoutI.lift (fun _ => signCharZMod3) (1 : Unit →* (ZMod 3)ˣ) freeGroupTwoSignChar_compat

@[simp]
theorem freeGroupTwoSignChar_of (b : Bool) (g : Multiplicative ℤ) :
    freeGroupTwoSignChar (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) b g) = signCharZMod3 g :=
  Monoid.PushoutI.lift_of (φ := freeGroupTwoDiagram) (fun _ => signCharZMod3)
    (1 : Unit →* (ZMod 3)ˣ) freeGroupTwoSignChar_compat g

/-- One-dimensional `𝔽₃`-vector space on which both generators of `ℤ * ℤ` act by `-1`, providing
both a nontrivial coboundary witness and the sharp counterexample module where
`M^{G₀} = 0`, `M^{G₁} = 0`, and `M^{H₀} = 𝔽₃ ≠ 0`. -/
@[ext]
structure SignModThreeModule where
  /-- Underlying element of `ZMod 3`. -/
  val : ZMod 3

namespace SignModThreeModule

instance instZero : Zero SignModThreeModule := ⟨⟨0⟩⟩

instance instAdd : Add SignModThreeModule := ⟨fun x y => ⟨x.val + y.val⟩⟩

instance instNeg : Neg SignModThreeModule := ⟨fun x => ⟨-x.val⟩⟩

instance instSub : Sub SignModThreeModule := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance instSMulNat : SMul ℕ SignModThreeModule := ⟨fun n x => ⟨n • x.val⟩⟩

instance instSMulInt : SMul ℤ SignModThreeModule := ⟨fun n x => ⟨n • x.val⟩⟩

instance instSMulZMod : SMul (ZMod 3) SignModThreeModule := ⟨fun r x => ⟨r * x.val⟩⟩

instance instAddCommGroup : AddCommGroup SignModThreeModule :=
  Function.Injective.addCommGroup val (fun _ _ h => SignModThreeModule.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule : Module (ZMod 3) SignModThreeModule :=
  Function.Injective.module (ZMod 3)
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => SignModThreeModule.ext h) (fun _ _ => rfl)

instance instActionUnit : DistribMulAction Unit SignModThreeModule where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance instCommUnit : SMulCommClass Unit (ZMod 3) SignModThreeModule :=
  ⟨fun _ _ _ => rfl⟩

instance instActionInt : DistribMulAction (Multiplicative ℤ) SignModThreeModule where
  smul g x := ⟨(signCharZMod3 g : ZMod 3) * x.val⟩
  one_smul x := SignModThreeModule.ext (by
    change (signCharZMod3 1 : ZMod 3) * x.val = x.val
    rw [map_one, Units.val_one, one_mul])
  mul_smul g h x := SignModThreeModule.ext (by
    change (signCharZMod3 (g * h) : ZMod 3) * x.val =
      (signCharZMod3 g : ZMod 3) * ((signCharZMod3 h : ZMod 3) * x.val)
    rw [map_mul, Units.val_mul, mul_assoc])
  smul_zero _ := SignModThreeModule.ext (mul_zero _)
  smul_add _ x y := SignModThreeModule.ext (mul_add _ x.val y.val)

instance instCommInt : SMulCommClass (Multiplicative ℤ) (ZMod 3) SignModThreeModule :=
  ⟨fun _ r x => SignModThreeModule.ext (mul_left_comm _ r x.val)⟩

instance instActionFreeGroupTwo : DistribMulAction FreeGroupTwo SignModThreeModule where
  smul γ x := ⟨(freeGroupTwoSignChar γ : ZMod 3) * x.val⟩
  one_smul x := SignModThreeModule.ext (by
    change (freeGroupTwoSignChar 1 : ZMod 3) * x.val = x.val
    rw [map_one, Units.val_one, one_mul])
  mul_smul γ₁ γ₂ x := SignModThreeModule.ext (by
    change (freeGroupTwoSignChar (γ₁ * γ₂) : ZMod 3) * x.val =
      (freeGroupTwoSignChar γ₁ : ZMod 3) * ((freeGroupTwoSignChar γ₂ : ZMod 3) * x.val)
    rw [map_mul, Units.val_mul, mul_assoc])
  smul_zero _ := SignModThreeModule.ext (mul_zero _)
  smul_add _ x y := SignModThreeModule.ext (mul_add _ x.val y.val)

instance instCommFreeGroupTwo : SMulCommClass FreeGroupTwo (ZMod 3) SignModThreeModule :=
  ⟨fun _ r x => SignModThreeModule.ext (mul_left_comm _ r x.val)⟩

@[simp]
theorem smul_int_val (g : Multiplicative ℤ) (x : SignModThreeModule) :
    (g • x).val = (signCharZMod3 g : ZMod 3) * x.val :=
  rfl

@[simp]
theorem smul_freeGroupTwo_val (γ : FreeGroupTwo) (x : SignModThreeModule) :
    (γ • x).val = (freeGroupTwoSignChar γ : ZMod 3) * x.val :=
  rfl

@[simp]
theorem sub_val (x y : SignModThreeModule) : (x - y).val = x.val - y.val := rfl

@[simp]
theorem zero_val : (0 : SignModThreeModule).val = 0 := rfl

instance instCompatOf (b : Bool) :
    CompatibleAction SignModThreeModule (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) b) where
  map_smul_compat g x := SignModThreeModule.ext (by
    rw [smul_freeGroupTwo_val, freeGroupTwoSignChar_of, smul_int_val])

instance instCompatDiagram (b : Bool) :
    CompatibleAction SignModThreeModule (freeGroupTwoDiagram b) where
  map_smul_compat u x := by
    cases u
    refine SignModThreeModule.ext ?_
    change (signCharZMod3 1 : ZMod 3) * x.val = x.val
    rw [map_one, Units.val_one, one_mul]

end SignModThreeModule

theorem signCharZMod3_ofAdd_one : signCharZMod3 (Multiplicative.ofAdd 1) = -1 :=
  zpow_one (-1 : (ZMod 3)ˣ)

theorem invariantsH0_int_signModThree_eq_bot :
    InvariantsH0 (ZMod 3) (Multiplicative ℤ) SignModThreeModule = ⊥ := by
  have hfin : ∀ v : ZMod 3, ((-1 : (ZMod 3)ˣ) : ZMod 3) * v = v → v = 0 := by
    decide
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 := congrArg SignModThreeModule.val (hx (Multiplicative.ofAdd 1))
  rw [SignModThreeModule.smul_int_val, signCharZMod3_ofAdd_one] at h1
  exact SignModThreeModule.ext (hfin x.val h1)

/-- Concrete nonzero coboundary witness on `SignModThreeModule` (distinct producer of
`OneCoboundary`). -/
theorem signCoboundary_mem_and_ne_zero :
    coboundaryOf (ZMod 3) (Multiplicative ℤ) SignModThreeModule (⟨1⟩ : SignModThreeModule) ∈
        OneCoboundary (ZMod 3) (Multiplicative ℤ) SignModThreeModule ∧
      coboundaryOf (ZMod 3) (Multiplicative ℤ) SignModThreeModule (⟨1⟩ : SignModThreeModule) ≠
        0 := by
  refine ⟨coboundaryOf_mem_oneCoboundary (⟨1⟩ : SignModThreeModule), fun hzero => ?_⟩
  have hmem : (⟨1⟩ : SignModThreeModule) ∈
      LinearMap.ker (coboundaryOf (ZMod 3) (Multiplicative ℤ) SignModThreeModule) := hzero
  rw [ker_coboundaryOf_eq_invariantsH0, invariantsH0_int_signModThree_eq_bot,
    Submodule.mem_bot] at hmem
  exact absurd (congrArg SignModThreeModule.val hmem) (by decide)

/-- Nonzero semidirect section witness associated to `freeGroupTwoFstCocycle` (distinct producer of
`SemidirectGroup` sections). -/
theorem semidirectSection_freeGroupTwo_ne_trivial :
    (oneCocycleEquivSemidirectSection ℤ FreeGroupTwo
        (TrivialActionModule ℤ) freeGroupTwoFstCocycle).1 ≠
      (oneCocycleEquivSemidirectSection ℤ FreeGroupTwo
        (TrivialActionModule ℤ) 0).1 := by
  intro hEq
  have hc : freeGroupTwoFstCocycle = 0 :=
    (oneCocycleEquivSemidirectSection ℤ FreeGroupTwo (TrivialActionModule ℤ)).injective
      (Subtype.ext hEq)
  apply mkH1_freeGroupTwoFstCocycle_ne_zero
  rw [hc, map_zero]

end ModularityLifting.IharaCongruence.SemidirectCocycle
