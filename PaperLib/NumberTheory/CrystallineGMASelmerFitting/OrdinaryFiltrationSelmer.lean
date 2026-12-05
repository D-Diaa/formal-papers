module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.UnramifiedCocyclePurity

/-!
# Greenberg Ordinary Filtrations, Sah's Lemma, and Ordinary GMA Purity

This module develops two-step ordinary filtrations, wrapped subrepresentations and quotients,
functorial pushforward on algebraic `FirstCohomology`, Greenberg's ordinary and strict local Selmer
subspaces, Sah's Lemma, automatic ordinary / unramified purity for Bellaïche–Chenevier GMA
extension cocycle classes under separated inertial characters, and closed exact categories of
representations, strictly under standard Lean axioms.

## Main declarations

* `OrdinaryFiltration`, `SubRep`, `OrdinaryQuotient`: `G`-stable `R`-submodules `Fil⁺ V ≤ V` and
  wrapped subrepresentation / quotient carriers avoiding orphan instances on `Submodule.Quotient`.
* `cocycleMapLinearMap`, `cohomMapLinearMap`: functorial pushforward on `FirstCohomology`.
* `greenbergOrdinaryH1`, `greenbergStrictH1`, `greenbergStrictH1_le_greenbergOrdinaryH1`,
  `unramifiedH1_le_greenbergOrdinaryH1`: Greenberg ordinary and strict local conditions.
* `firstCohomology_eq_bot_of_central_aut`, `mem_greenbergOrdinaryH1_of_central_aut`: Sah's Lemma
  and automatic membership in `greenbergOrdinaryH1`.
* `gmaCocycleClass_mem_greenbergOrdinaryH1_of_upperRight_filPlus`,
  `gmaCocycleClass_mem_greenbergOrdinaryH1_of_separated_chars`,
  `gmaCocycleClass_mem_unramifiedH1_of_distinct_inertial_chars`: local ordinary and unramified
  purity for GMA extension classes.
* `exists_strict_lt_greenbergOrdinaryH1_and_sah_witness`: non-vacuity and sharpness witness.
* `RepObj`, `ExactRepCategory`: bundled `k`-linear `G`-representations and closed exact categories.
-/

public section

namespace NumberTheory.CrystallineGMASelmerFitting

open NumberTheory GaloisDeformation

/-! ### Section 1: Ordinary Filtrations, Quotient Action, Functorial Cohomology, and Greenberg H¹ -/

/-- A `G`-stable `R`-submodule `filPlus ≤ V`, defining a two-step ordinary filtration on `V`. -/
@[ext]
structure OrdinaryFiltration (R G V : Type*) [Ring R] [Group G]
    [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V] where
  /-- The `G`-stable `R`-submodule `Fil^+ V ≤ V`. -/
  filPlus : Submodule R V
  /-- `G`-stability of `filPlus`. -/
  smul_mem' : ∀ (g : G) {v : V}, v ∈ filPlus → g • v ∈ filPlus

/-- `G`-stability of `F.filPlus`. -/
theorem OrdinaryFiltration.smul_mem {R G V : Type*} [Ring R] [Group G]
    [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
    (F : OrdinaryFiltration R G V) (g : G) {v : V} (hv : v ∈ F.filPlus) :
    g • v ∈ F.filPlus := F.smul_mem' g hv

/-- Wrapped carrier for the `G`-subrepresentation `F.filPlus ≤ V`. -/
@[ext]
structure SubRep {R G V : Type*} [Ring R] [Group G]
    [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
    (F : OrdinaryFiltration R G V) where
  /-- Construct a `SubRep F` element from an element of `F.filPlus`. -/
  of ::
  /-- Underlying element of `F.filPlus`. -/
  val : F.filPlus

namespace SubRep
variable {R G V : Type*} [Ring R] [Group G]
  [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
  {F : OrdinaryFiltration R G V}

instance instAddCommGroup : AddCommGroup (SubRep F) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := SubRep.ext (add_assoc _ _ _)
  zero_add _ := SubRep.ext (zero_add _)
  add_zero _ := SubRep.ext (add_zero _)
  nsmul_zero _ := SubRep.ext (zero_smul ℕ _)
  nsmul_succ _ _ := SubRep.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := SubRep.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := SubRep.ext (zero_zsmul _)
  zsmul_succ' _ _ := SubRep.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SubRep.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := SubRep.ext (neg_add_cancel _)
  add_comm _ _ := SubRep.ext (add_comm _ _)

instance instModule : Module R (SubRep F) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := SubRep.ext (one_smul R _)
  mul_smul _ _ _ := SubRep.ext (mul_smul _ _ _)
  smul_zero _ := SubRep.ext (smul_zero _)
  smul_add _ _ _ := SubRep.ext (smul_add _ _ _)
  add_smul _ _ _ := SubRep.ext (add_smul _ _ _)
  zero_smul _ := SubRep.ext (zero_smul R _)

instance instDistribMulAction : DistribMulAction G (SubRep F) where
  smul g x := ⟨⟨g • x.val.1, F.smul_mem g x.val.2⟩⟩
  one_smul _ := SubRep.ext <| Subtype.ext (one_smul G _)
  mul_smul _ _ _ := SubRep.ext <| Subtype.ext (mul_smul _ _ _)
  smul_zero _ := SubRep.ext <| Subtype.ext (smul_zero _)
  smul_add _ _ _ := SubRep.ext <| Subtype.ext (smul_add _ _ _)

instance instSMulCommClass : SMulCommClass G R (SubRep F) where
  smul_comm g r x := SubRep.ext <| Subtype.ext (smul_comm g r x.val.1)

@[simp, grind =] theorem val_zero : (0 : SubRep F).val = 0 := by rfl

@[simp, grind =] theorem val_add (x y : SubRep F) : (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem val_smul (r : R) (x : SubRep F) : (r • x).val = r • x.val := by rfl

@[simp, grind =] theorem val_smul_group (g : G) (x : SubRep F) :
    ((g • x).val : V) = g • (x.val : V) := by rfl

/-- Canonical `G`-equivariant `R`-linear inclusion `SubRep F →ₗ[R] V`. -/
def subtype (F : OrdinaryFiltration R G V) : SubRep F →ₗ[R] V where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem subtype_def (F : OrdinaryFiltration R G V) :
    (SubRep.subtype F : SubRep F → V) = fun x ↦ x.val.1 := by rfl

@[simp, grind =] theorem subtype_apply (F : OrdinaryFiltration R G V) (x : SubRep F) :
    SubRep.subtype F x = x.val.1 := by rfl

theorem subtype_injective (F : OrdinaryFiltration R G V) : Function.Injective (SubRep.subtype F) :=
  fun _ _ h ↦ SubRep.ext (Subtype.ext h)

theorem subtype_smul (F : OrdinaryFiltration R G V) (g : G) (x : SubRep F) :
    SubRep.subtype F (g • x) = g • SubRep.subtype F x := by rfl
end SubRep

/-- Wrapped quotient carrier `V ⧸ F.filPlus` with its induced `G`-action (avoiding orphan
instances on `Submodule.Quotient`). -/
@[ext]
structure OrdinaryQuotient {R G V : Type*} [Ring R] [Group G]
    [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
    (F : OrdinaryFiltration R G V) where
  /-- Construct an element of `OrdinaryQuotient F` from `V ⧸ F.filPlus`. -/
  of ::
  /-- Underlying quotient element in `V ⧸ F.filPlus`. -/
  val : V ⧸ F.filPlus

namespace OrdinaryQuotient
variable {R G V : Type*} [Ring R] [Group G]
  [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
  {F : OrdinaryFiltration R G V}

instance instAddCommGroup : AddCommGroup (OrdinaryQuotient F) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := OrdinaryQuotient.ext (add_assoc _ _ _)
  zero_add _ := OrdinaryQuotient.ext (zero_add _)
  add_zero _ := OrdinaryQuotient.ext (add_zero _)
  nsmul_zero _ := OrdinaryQuotient.ext (zero_smul ℕ _)
  nsmul_succ _ _ := OrdinaryQuotient.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := OrdinaryQuotient.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := OrdinaryQuotient.ext (zero_zsmul _)
  zsmul_succ' _ _ := OrdinaryQuotient.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := OrdinaryQuotient.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := OrdinaryQuotient.ext (neg_add_cancel _)
  add_comm _ _ := OrdinaryQuotient.ext (add_comm _ _)

instance instModule : Module R (OrdinaryQuotient F) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := OrdinaryQuotient.ext (one_smul R _)
  mul_smul _ _ _ := OrdinaryQuotient.ext (mul_smul _ _ _)
  smul_zero _ := OrdinaryQuotient.ext (smul_zero _)
  smul_add _ _ _ := OrdinaryQuotient.ext (smul_add _ _ _)
  add_smul _ _ _ := OrdinaryQuotient.ext (add_smul _ _ _)
  zero_smul _ := OrdinaryQuotient.ext (zero_smul R _)

instance instDistribMulAction : DistribMulAction G (OrdinaryQuotient F) where
  smul g x :=
    ⟨Submodule.mapQ F.filPlus F.filPlus
      ({ toFun := fun v ↦ g • v, map_add' := fun _ _ ↦ smul_add g _ _,
         map_smul' := fun r v ↦ by simp [smul_comm] } : V →ₗ[R] V)
      (fun v hv ↦ F.smul_mem g hv) x.val⟩
  one_smul x := OrdinaryQuotient.ext <| by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective F.filPlus x.val
    have hx : x = ⟨Submodule.Quotient.mk v⟩ := OrdinaryQuotient.ext hv.symm
    subst hx
    change Submodule.Quotient.mk ((1 : G) • v) = Submodule.Quotient.mk v
    rw [one_smul]
  mul_smul g₁ g₂ x := OrdinaryQuotient.ext <| by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective F.filPlus x.val
    have hx : x = ⟨Submodule.Quotient.mk v⟩ := OrdinaryQuotient.ext hv.symm
    subst hx
    change Submodule.Quotient.mk ((g₁ * g₂) • v) = Submodule.Quotient.mk (g₁ • (g₂ • v))
    rw [mul_smul]
  smul_zero g := OrdinaryQuotient.ext (map_zero _)
  smul_add g x y := OrdinaryQuotient.ext (map_add _ x.val y.val)

instance instSMulCommClass : SMulCommClass G R (OrdinaryQuotient F) where
  smul_comm g r x := OrdinaryQuotient.ext <| by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective F.filPlus x.val
    have hx : x = ⟨Submodule.Quotient.mk v⟩ := OrdinaryQuotient.ext hv.symm
    subst hx; change Submodule.Quotient.mk (g • (r • v)) = r • Submodule.Quotient.mk (g • v)
    rw [smul_comm]; rfl

@[simp, grind =] theorem val_zero : (0 : OrdinaryQuotient F).val = 0 := by rfl

@[simp, grind =] theorem val_add (x y : OrdinaryQuotient F) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem val_smul (r : R) (x : OrdinaryQuotient F) :
    (r • x).val = r • x.val := by rfl
end OrdinaryQuotient

namespace OrdinaryFiltration
variable {R G V : Type*} [Ring R] [Group G]
  [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]

/-- Canonical `G`-equivariant quotient projection `V →ₗ[R] OrdinaryQuotient F`. -/
def toQuotient (F : OrdinaryFiltration R G V) : V →ₗ[R] OrdinaryQuotient F where
  toFun v := ⟨Submodule.Quotient.mk v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toQuotient_def (F : OrdinaryFiltration R G V) :
    (F.toQuotient : V → OrdinaryQuotient F) = fun v ↦ ⟨Submodule.Quotient.mk v⟩ := by rfl

@[simp, grind =] theorem toQuotient_apply_val (F : OrdinaryFiltration R G V) (v : V) :
    (F.toQuotient v).val = Submodule.Quotient.mk v := by rfl

theorem toQuotient_surjective (F : OrdinaryFiltration R G V) :
    Function.Surjective F.toQuotient := fun x ↦ by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective F.filPlus x.val
  exact ⟨v, OrdinaryQuotient.ext hv⟩

@[simp, grind =] theorem toQuotient_smul (F : OrdinaryFiltration R G V) (g : G) (v : V) :
    F.toQuotient (g • v) = g • F.toQuotient v := by apply OrdinaryQuotient.ext; rfl

@[simp, grind =] theorem ker_toQuotient (F : OrdinaryFiltration R G V) :
    LinearMap.ker F.toQuotient = F.filPlus := by
  ext v; rw [LinearMap.mem_ker, OrdinaryQuotient.ext_iff, toQuotient_apply_val,
    OrdinaryQuotient.val_zero, Submodule.Quotient.mk_eq_zero]

@[simp, grind =] theorem toQuotient_eq_zero_iff (F : OrdinaryFiltration R G V) {v : V} :
    F.toQuotient v = 0 ↔ v ∈ F.filPlus := by rw [← LinearMap.mem_ker, ker_toQuotient]

theorem exact_subtype_toQuotient (F : OrdinaryFiltration R G V) :
    Function.Exact (SubRep.subtype F) F.toQuotient := by
  rw [LinearMap.exact_iff, ker_toQuotient]; ext v
  simp only [LinearMap.mem_range, SubRep.subtype_apply]
  exact ⟨fun hv ↦ ⟨⟨⟨v, hv⟩⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.val.2⟩
end OrdinaryFiltration

section FunctorialCohomology
variable (R G : Type*) [Ring R] [Group G]

/-- Pushforward of `1`-cocycles along a `G`-equivariant `R`-linear map `f : M →ₗ[R] N`. -/
def cocycleMapLinearMap {M N : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    oneCocycleSubmodule R G M →ₗ[R] oneCocycleSubmodule R G N where
  toFun c := ⟨fun g ↦ f (c.1 g), fun g₁ g₂ ↦ by dsimp only; rw [c.2 g₁ g₂, map_add, hf]⟩
  map_add' _ _ := by ext g; exact map_add f _ _
  map_smul' r _ := by ext g; exact map_smul f r _

theorem cocycleMapLinearMap_def {M N : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (c : oneCocycleSubmodule R G M) (g : G) :
    (cocycleMapLinearMap R G f hf c : G → N) g = f ((c : G → M) g) := by rfl

@[simp, grind =] theorem cocycleMapLinearMap_apply {M N : Type*} [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (c : oneCocycleSubmodule R G M) (g : G) :
    (cocycleMapLinearMap R G f hf c : G → N) g = f ((c : G → M) g) := by rfl

private lemma cocycleMap_coboundary_le {M N : Type*} [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    (oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype ≤
      LinearMap.ker ((firstCohomologyLinearMk R G N).comp (cocycleMapLinearMap R G f hf)) := by
  intro c hc
  rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hc
  obtain ⟨m, hm⟩ := hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists]
  exact ⟨f m, fun g ↦ by
    change f ((c : G → M) g) = g • f m - f m; rw [← hm, principalOneCoboundary_apply, map_sub, hf]⟩

/-- Functorial `R`-linear pushforward `H¹(G, M) →ₗ[R] H¹(G, N)` along a `G`-equivariant
`R`-linear map `f : M →ₗ[R] N`. -/
def cohomMapLinearMap {M N : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    FirstCohomology G M →ₗ[R] FirstCohomology G N :=
  Submodule.liftQ ((oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype)
    ((firstCohomologyLinearMk R G N).comp (cocycleMapLinearMap R G f hf))
    (cocycleMap_coboundary_le R G f hf)

theorem cohomMapLinearMap_def {M N : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    (cohomMapLinearMap R G f hf).comp (firstCohomologyLinearMk R G M) =
      (firstCohomologyLinearMk R G N).comp (cocycleMapLinearMap R G f hf) := by ext c; rfl

@[grind =] theorem cohomMapLinearMap_apply_mk {M N : Type*} [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (c : oneCocycleSubmodule R G M) :
    cohomMapLinearMap R G f hf (firstCohomologyLinearMk R G M c) =
      firstCohomologyLinearMk R G N (cocycleMapLinearMap R G f hf c) := by rfl

@[simp] theorem cohomMapLinearMap_apply_firstCohomologyMk {M N : Type*} [AddCommGroup M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (c : oneCocycleAddSubgroup G M) :
    cohomMapLinearMap R G f hf (firstCohomologyMk G M c) =
      firstCohomologyLinearMk R G N (cocycleMapLinearMap R G f hf ⟨c.1, c.2⟩) := by rfl
end FunctorialCohomology

section GreenbergOrdinary
variable (R : Type*) [Ring R]

/-- **Greenberg's ordinary local condition**:
`H¹_ord(D, I; V, F) = ker(H¹(D, V) → H¹(D, V / Fil⁺ V) → H¹(I, V / Fil⁺ V))`. -/
def greenbergOrdinaryH1 {I D V : Type*} [Group I] [Group D] (ι : I →* D)
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) : Submodule R (FirstCohomology D V) :=
  LinearMap.ker ((cohomPullbackLinearMap R ι (OrdinaryQuotient F)).comp
    (cohomMapLinearMap R D F.toQuotient F.toQuotient_smul))

theorem greenbergOrdinaryH1_def {I D V : Type*} [Group I] [Group D] (ι : I →* D)
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) :
    greenbergOrdinaryH1 R ι F =
      LinearMap.ker ((cohomPullbackLinearMap R ι (OrdinaryQuotient F)).comp
        (cohomMapLinearMap R D F.toQuotient F.toQuotient_smul)) := by rfl

@[simp, grind =] theorem mem_greenbergOrdinaryH1_iff {I D V : Type*} [Group I] [Group D]
    {ι : I →* D} [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    {F : OrdinaryFiltration R D V} {x : FirstCohomology D V} :
    x ∈ greenbergOrdinaryH1 R ι F ↔
      cohomPullbackLinearMap R ι (OrdinaryQuotient F)
        (cohomMapLinearMap R D F.toQuotient F.toQuotient_smul x) = 0 := by rfl

/-- **Strict Greenberg local condition**: `H¹_str(D; V, F) = ker(H¹(D, V) → H¹(D, V / Fil⁺ V))`. -/
def greenbergStrictH1 {D V : Type*} [Group D]
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) : Submodule R (FirstCohomology D V) :=
  LinearMap.ker (cohomMapLinearMap R D F.toQuotient F.toQuotient_smul)

theorem greenbergStrictH1_def {D V : Type*} [Group D]
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) :
    greenbergStrictH1 R F =
      LinearMap.ker (cohomMapLinearMap R D F.toQuotient F.toQuotient_smul) := by rfl

@[simp, grind =] theorem mem_greenbergStrictH1_iff {D V : Type*} [Group D]
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    {F : OrdinaryFiltration R D V} {x : FirstCohomology D V} :
    x ∈ greenbergStrictH1 R F ↔
      cohomMapLinearMap R D F.toQuotient F.toQuotient_smul x = 0 := by rfl

/-- Strict Greenberg classes are always Greenberg ordinary: `H¹_str ≤ H¹_ord`. -/
theorem greenbergStrictH1_le_greenbergOrdinaryH1 {I D V : Type*} [Group I] [Group D] (ι : I →* D)
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) :
    greenbergStrictH1 R F ≤ greenbergOrdinaryH1 R ι F := fun x hx ↦ by
  rw [mem_greenbergOrdinaryH1_iff, (mem_greenbergStrictH1_iff R).mp hx, map_zero]

/-- Unramified classes are always Greenberg ordinary: `H¹_ur ≤ H¹_ord`. -/
theorem unramifiedH1_le_greenbergOrdinaryH1 {I D V : Type*} [Group I] [Group D] (ι : I →* D)
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) :
    unramifiedH1 R ι V ≤ greenbergOrdinaryH1 R ι F := fun x hx ↦ by
  obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := D) (M := V) x
  rw [mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists] at hx
  obtain ⟨m, hm⟩ := hx
  rw [mem_greenbergOrdinaryH1_iff, cohomMapLinearMap_apply_mk, cohomPullbackLinearMap_apply_mk,
    firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨PullbackAction.of (F.toQuotient m.val), fun σ ↦ PullbackAction.ext ?_⟩
  have hσ := congrArg (fun z : PullbackAction ι V ↦ F.toQuotient z.val) (hm σ)
  simpa [PullbackAction.val_sub, PullbackAction.val_smul_group] using hσ

/-- **Sah's Lemma**: if `τ ∈ G` is central and `m ↦ τ • m - m` is bijective on `M`, then every
`1`-cocycle is a coboundary and `H¹(G, M) = 0`. -/
theorem firstCohomology_eq_bot_of_central_aut {G M : Type*} [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (τ : G) (hcent : ∀ g : G, τ * g = g * τ)
    (hbij : Function.Bijective (fun m : M ↦ τ • m - m)) :
    (⊤ : Submodule R (FirstCohomology G M)) = ⊥ := by
  rw [eq_bot_iff]; intro x _; rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) x
  rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
  obtain ⟨m, hm⟩ := hbij.2 ((c : G → M) τ)
  refine ⟨m, fun g ↦ hbij.1 ?_⟩
  change τ • (c : G → M) g - (c : G → M) g = τ • (g • m - m) - (g • m - m)
  have hcomm : (c : G → M) (τ * g) = (c : G → M) (g * τ) := congrArg (c : G → M) (hcent g)
  rw [c.2 τ g, c.2 g τ] at hcomm
  have hstep : τ • (c : G → M) g - (c : G → M) g = g • (c : G → M) τ - (c : G → M) τ := by
    have h := congrArg (fun z ↦ z - (c : G → M) τ - (c : G → M) g) hcomm
    abel_nf at h ⊢; exact h
  have hgt : g • (τ • m) = τ • (g • m) := by rw [← mul_smul, ← mul_smul, hcent g]
  have hm' : τ • m - m = (c : G → M) τ := hm
  rw [hstep, ← hm', smul_sub, hgt, smul_sub]; abel

/-- Every class in `H¹(D, V)` lies in `greenbergOrdinaryH1` when `I` has a central element `τ`
such that `τ - 1` acts bijectively on `OrdinaryQuotient F`. -/
theorem mem_greenbergOrdinaryH1_of_central_aut {I D V : Type*} [Group I] [Group D] (ι : I →* D)
    [AddCommGroup V] [Module R V] [DistribMulAction D V] [SMulCommClass D R V]
    (F : OrdinaryFiltration R D V) (τ : I) (hcent : ∀ σ : I, τ * σ = σ * τ)
    (hbij : Function.Bijective (fun q : OrdinaryQuotient F ↦ ι τ • q - q))
    (x : FirstCohomology D V) : x ∈ greenbergOrdinaryH1 R ι F := by
  rw [mem_greenbergOrdinaryH1_iff]
  have hbij' : Function.Bijective (fun q : PullbackAction ι (OrdinaryQuotient F) ↦ τ • q - q) :=
    ⟨fun q₁ q₂ h ↦ PullbackAction.ext (hbij.1 (congrArg PullbackAction.val h)), fun q ↦ by
      obtain ⟨u, hu⟩ := hbij.2 q.val; exact ⟨PullbackAction.of u, PullbackAction.ext hu⟩⟩
  have hbot := firstCohomology_eq_bot_of_central_aut R τ hcent hbij'
  exact (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
end GreenbergOrdinary

section GMAOrdinaryPurity
variable {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
  [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

/-- **GMA Ordinary Purity (Upper-Right into `Fil⁺`)**: if on `I`, the GMA extension cocycle
values map to `0` in `OrdinaryQuotient F`, then the pulled-back GMA extension class lies in
`greenbergOrdinaryH1 R ι F`. -/
theorem gmaCocycleClass_mem_greenbergOrdinaryH1_of_upperRight_filPlus {I_grp D : Type*}
    [Group I_grp] [Group D] (δ : D →* G) (ι : I_grp →* D) (M : Type*) [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (F : OrdinaryFiltration R D
      (PullbackAction δ
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M)))
    (hfil : ∀ σ : I_grp,
      F.toQuotient (PullbackAction.of (gmaCocycle hinj hI hIS ρ φ (δ (ι σ)))) = 0) :
    cohomPullbackLinearMap R δ _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈
      greenbergOrdinaryH1 R ι F := by
  rw [gmaCocycleClass_apply, cohomPullbackLinearMap_apply_firstCohomologyMk,
    mem_greenbergOrdinaryH1_iff, cohomMapLinearMap_apply_mk, cohomPullbackLinearMap_apply_mk,
    firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨0, fun σ ↦ PullbackAction.ext ?_⟩
  rw [PullbackAction.val_sub, PullbackAction.val_smul_group, PullbackAction.val_zero, smul_zero,
    sub_self]
  change ((cocyclePullbackLinearMap R ι (OrdinaryQuotient F)
    (cocycleMapLinearMap R D F.toQuotient F.toQuotient_smul
      (cocyclePullbackLinearMap R δ _
        ⟨gmaCocycle hinj hI hIS ρ φ, isOneCocycle_gmaCocycle hinj hI hIS ρ φ⟩)) :
      I_grp → PullbackAction ι (OrdinaryQuotient F)) σ).val = 0
  rw [cocyclePullbackLinearMap_def, cocycleMapLinearMap_apply, cocyclePullbackLinearMap_def]
  exact hfil σ

/-- **GMA Ordinary Purity from Separated Inertial Characters**: if `I` has a central element `τ`
for which `ι τ - 1` acts bijectively on `OrdinaryQuotient F`, then the pulled-back GMA extension
class automatically lies in `greenbergOrdinaryH1 R ι F`. -/
theorem gmaCocycleClass_mem_greenbergOrdinaryH1_of_separated_chars {I_grp D : Type*}
    [Group I_grp] [Group D] (δ : D →* G) (ι : I_grp →* D) (M : Type*) [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (F : OrdinaryFiltration R D
      (PullbackAction δ
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M)))
    (τ : I_grp) (hcent : ∀ σ : I_grp, τ * σ = σ * τ)
    (hbij : Function.Bijective (fun q : OrdinaryQuotient F ↦ ι τ • q - q)) :
    cohomPullbackLinearMap R δ _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈
      greenbergOrdinaryH1 R ι F :=
  mem_greenbergOrdinaryH1_of_central_aut R ι F τ hcent hbij _

/-- **Rank-`1 × 1` Automatic Unramified Purity for Distinct Inertial Characters**: over a field `k`,
if `τ ∈ I` is central and `ρ₁(δ(ι τ))₀₀ ≠ ρ₂(δ(ι τ))₀₀`, then the pulled-back GMA extension class
lies in `unramifiedH1 k ι`. -/
theorem gmaCocycleClass_mem_unramifiedH1_of_distinct_inertial_chars {k I_grp D : Type*}
    [Field k] [Algebra R k] [Group I_grp] [Group D] (δ : D →* G) (ι : I_grp →* D)
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ) (φ : B →ₗ[R] k)
    (τ : I_grp) (hcent : ∀ σ : I_grp, τ * σ = σ * τ)
    (hne : (blockGMADiagLeftRep (S := k) hinj hI hIk ρ (δ (ι τ)) : Matrix (Fin 1) (Fin 1) k) 0 0 ≠
      (blockGMADiagRightRep (S := k) hinj hI hIk ρ (δ (ι τ)) : Matrix (Fin 1) (Fin 1) k) 0 0) :
    cohomPullbackLinearMap k δ _ (gmaCocycleClass (S := k) k hinj hI hIk ρ φ) ∈
      unramifiedH1 k ι _ := by
  let ρ₁ := blockGMADiagLeftRep (S := k) hinj hI hIk ρ
  let ρ₂ := blockGMADiagRightRep (S := k) hinj hI hIk ρ
  let a : k := (ρ₁ (δ (ι τ)) : Matrix (Fin 1) (Fin 1) k) 0 0
  let b : k := (ρ₂ (δ (ι τ)) : Matrix (Fin 1) (Fin 1) k) 0 0
  have hb_inv : (↑(ρ₂ (δ (ι τ)))⁻¹ : Matrix (Fin 1) (Fin 1) k) 0 0 * b = 1 := by
    simpa [Matrix.mul_apply, b] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) k ↦ M 0 0) (Units.inv_mul (ρ₂ (δ (ι τ))))
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul_eq_one hb_inv
  have hinv_eq : (↑(ρ₂ (δ (ι τ)))⁻¹ : Matrix (Fin 1) (Fin 1) k) 0 0 = b⁻¹ :=
    eq_inv_of_mul_eq_one_left hb_inv
  have hratio : a * b⁻¹ - 1 ≠ 0 := fun h0 ↦ hne <| by
    have h1 : a * b⁻¹ = 1 := sub_eq_zero.mp h0
    calc a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb_ne, mul_one]
      _ = b := by rw [h1, one_mul]
  have hact : ∀ X : PullbackAction ι (PullbackAction δ (BlockGMAAdjoint ρ₁ ρ₂ k)),
      (τ • X - X).val.val.toMatrix 0 0 = (a * b⁻¹ - 1) * X.val.val.toMatrix 0 0 := fun X ↦ by
    simp only [PullbackAction.val_sub, PullbackAction.val_smul_group, BlockGMAAdjoint.toMatrix_sub,
      BlockGMAAdjoint.toMatrix_smul_group, Matrix.sub_apply, matMulRight_apply, matMulLeft_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul, hinv_eq]
    change b⁻¹ * (a * X.val.val.toMatrix 0 0) - X.val.val.toMatrix 0 0 = _; ring
  have hbij : Function.Bijective
      (fun X : PullbackAction ι (PullbackAction δ (BlockGMAAdjoint ρ₁ ρ₂ k)) ↦ τ • X - X) := by
    refine ⟨fun X₁ X₂ h ↦ ?_, fun Y ↦ ?_⟩
    · apply PullbackAction.ext; apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      have h0 := congrArg (fun Z : PullbackAction ι _ ↦ Z.val.val.toMatrix 0 0) h
      rw [hact X₁, hact X₂] at h0; exact mul_left_cancel₀ hratio h0
    · refine ⟨PullbackAction.of (PullbackAction.of ⟨Matrix.of fun _ _ ↦
        (a * b⁻¹ - 1)⁻¹ * Y.val.val.toMatrix 0 0⟩), ?_⟩
      apply PullbackAction.ext; apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, hact]
      change (a * b⁻¹ - 1) * ((a * b⁻¹ - 1)⁻¹ * Y.val.val.toMatrix 0 0) = Y.val.val.toMatrix 0 0
      rw [← mul_assoc, mul_inv_cancel₀ hratio, one_mul]
  rw [mem_unramifiedH1_iff]
  have hbot := firstCohomology_eq_bot_of_central_aut k τ hcent hbij
  exact (Submodule.mem_bot k).mp (hbot ▸ Submodule.mem_top)
end GMAOrdinaryPurity

/-! ### Section 2: Non-Vacuity and Sharpness Witness -/

section OrdinaryWitness

@[ext]
private structure CharRatWrap {G : Type*} [Group G] (χ : G →* ℚˣ) where
  val : ℚ

private instance {G : Type*} [Group G] (χ : G →* ℚˣ) : AddCommGroup (CharRatWrap χ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := CharRatWrap.ext (add_assoc _ _ _)
  zero_add _ := CharRatWrap.ext (zero_add _)
  add_zero _ := CharRatWrap.ext (add_zero _)
  nsmul_zero _ := CharRatWrap.ext (zero_smul ℕ _)
  nsmul_succ _ _ := CharRatWrap.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := CharRatWrap.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := CharRatWrap.ext (zero_zsmul _)
  zsmul_succ' _ _ := CharRatWrap.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := CharRatWrap.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := CharRatWrap.ext (neg_add_cancel _)
  add_comm _ _ := CharRatWrap.ext (add_comm _ _)

private instance {G : Type*} [Group G] (χ : G →* ℚˣ) : Module ℚ (CharRatWrap χ) where
  smul r x := ⟨r * x.val⟩
  one_smul _ := CharRatWrap.ext (one_mul _)
  mul_smul _ _ _ := CharRatWrap.ext (mul_assoc _ _ _)
  smul_zero _ := CharRatWrap.ext (mul_zero _)
  smul_add _ _ _ := CharRatWrap.ext (mul_add _ _ _)
  add_smul _ _ _ := CharRatWrap.ext (add_mul _ _ _)
  zero_smul _ := CharRatWrap.ext (zero_mul _)

private instance {G : Type*} [Group G] (χ : G →* ℚˣ) : DistribMulAction G (CharRatWrap χ) where
  smul g x := ⟨(χ g : ℚ) * x.val⟩
  one_smul x := CharRatWrap.ext <| by change ((χ 1 : ℚˣ) : ℚ) * x.val = x.val; simp
  mul_smul g h x := CharRatWrap.ext <| by
    change ((χ (g * h) : ℚˣ) : ℚ) * x.val = (χ g : ℚ) * ((χ h : ℚ) * x.val)
    rw [map_mul, Units.val_mul, mul_assoc]
  smul_zero g := CharRatWrap.ext (mul_zero _)
  smul_add g x y := CharRatWrap.ext (mul_add _ _ _)

private instance {G : Type*} [Group G] (χ : G →* ℚˣ) : SMulCommClass G ℚ (CharRatWrap χ) where
  smul_comm g r x := CharRatWrap.ext <| by
    change (χ g : ℚ) * (r * x.val) = r * ((χ g : ℚ) * x.val); ring

/-- **Concrete Greenberg Strict-vs-Ordinary Sharpness and Sah Splitting Witness**:
(1) On `D = Multiplicative ℤ × Multiplicative ℤ` with inertia `ι = MonoidHom.inl` and the
trivial `1`-dimensional module with `Fil⁺ = ⊥`, `greenbergStrictH1 < greenbergOrdinaryH1` strictly.
(2) On `D' = ℤˣ × Multiplicative ℤ` with inertia `ι' = MonoidHom.inl` and the sign character
`χ(-1) = -1 ≠ 1` on inertia, Sah's Lemma forces `unramifiedH1 = ⊤` and `greenbergOrdinaryH1 = ⊤`.
-/
theorem exists_strict_lt_greenbergOrdinaryH1_and_sah_witness :
    let D := Multiplicative ℤ × Multiplicative ℤ
    let ι : Multiplicative ℤ →* D := MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)
    let D' := ℤˣ × Multiplicative ℤ
    let ι' : ℤˣ →* D' := MonoidHom.inl ℤˣ (Multiplicative ℤ)
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : DistribMulAction D V)
        (_ : SMulCommClass D ℚ V) (F : OrdinaryFiltration ℚ D V),
        greenbergStrictH1 ℚ F < greenbergOrdinaryH1 ℚ ι F) ∧
    (∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (_ : DistribMulAction D' W)
        (_ : SMulCommClass D' ℚ W) (F' : OrdinaryFiltration ℚ D' W),
        Nontrivial W ∧
        unramifiedH1 ℚ ι' W = ⊤ ∧
        greenbergOrdinaryH1 ℚ ι' F' = ⊤) := by
  let D := Multiplicative ℤ × Multiplicative ℤ
  let ι : Multiplicative ℤ →* D := MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)
  let D' := ℤˣ × Multiplicative ℤ
  let ι' : ℤˣ →* D' := MonoidHom.inl ℤˣ (Multiplicative ℤ)
  constructor
  · let V := CharRatWrap (1 : D →* ℚˣ)
    let F : OrdinaryFiltration ℚ D V :=
      { filPlus := ⊥, smul_mem' := fun _ _ hv ↦ by
          rw [Submodule.mem_bot] at hv ⊢; rw [hv, smul_zero] }
    refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, F,
      lt_of_le_of_ne (greenbergStrictH1_le_greenbergOrdinaryH1 ℚ ι F) fun heq ↦ ?_⟩
    let c : oneCocycleSubmodule ℚ D V :=
      ⟨fun g ↦ ⟨((Multiplicative.toAdd g.2 : ℤ) : ℚ)⟩, fun g₁ g₂ ↦ CharRatWrap.ext <| by
        change ((Multiplicative.toAdd (g₁.2 * g₂.2) : ℤ) : ℚ) =
          ((Multiplicative.toAdd g₁.2 : ℤ) : ℚ) +
            ((1 : ℚˣ) : ℚ) * ((Multiplicative.toAdd g₂.2 : ℤ) : ℚ)
        simp [toAdd_mul]⟩
    have hmem_ord : firstCohomologyLinearMk ℚ D V c ∈ greenbergOrdinaryH1 ℚ ι F := by
      rw [mem_greenbergOrdinaryH1_iff, cohomMapLinearMap_apply_mk, cohomPullbackLinearMap_apply_mk,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨0, fun σ ↦ PullbackAction.ext ?_⟩
      change ((cocyclePullbackLinearMap ℚ ι (OrdinaryQuotient F)
        (cocycleMapLinearMap ℚ D F.toQuotient F.toQuotient_smul c) :
          Multiplicative ℤ → PullbackAction ι (OrdinaryQuotient F)) σ).val =
        (σ • (0 : PullbackAction ι (OrdinaryQuotient F)) - 0).val
      rw [cocyclePullbackLinearMap_def, cocycleMapLinearMap_apply, smul_zero, sub_self,
        PullbackAction.val_zero]
      have h0 : (c : D → V) (ι σ) = 0 := CharRatWrap.ext <| by
        change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℚ) = 0; simp
      rw [h0, map_zero]
    rw [← heq, mem_greenbergStrictH1_iff, cohomMapLinearMap_apply_mk,
      firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists] at hmem_ord
    obtain ⟨m, hm⟩ := hmem_ord
    have h1 := congrArg OrdinaryQuotient.val (hm (1, Multiplicative.ofAdd (1 : ℤ)))
    have htriv_act : ((1, Multiplicative.ofAdd (1 : ℤ)) : D) • m = m := by
      obtain ⟨v, rfl⟩ := F.toQuotient_surjective m
      rw [← F.toQuotient_smul]
      congr 1; apply CharRatWrap.ext
      change ((1 : ℚˣ) : ℚ) * v.val = v.val; simp
    rw [htriv_act, sub_self] at h1
    change Submodule.Quotient.mk (⟨(1 : ℚ)⟩ : V) = 0 at h1
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact one_ne_zero (congrArg CharRatWrap.val ((Submodule.mem_bot ℚ).mp h1))
  · let χ : D' →* ℚˣ := (Units.map (Int.castRingHom ℚ).toMonoidHom).comp (MonoidHom.fst _ _)
    let W := CharRatWrap χ
    let F' : OrdinaryFiltration ℚ D' W :=
      { filPlus := ⊥, smul_mem' := fun _ _ hv ↦ by
          rw [Submodule.mem_bot] at hv ⊢; rw [hv, smul_zero] }
    have hcent : ∀ σ : ℤˣ, (-1 : ℤˣ) * σ = σ * (-1 : ℤˣ) := fun σ ↦ mul_comm _ _
    have hbijW : Function.Bijective (fun x : PullbackAction ι' W ↦ (-1 : ℤˣ) • x - x) := by
      have hact : ∀ x : PullbackAction ι' W,
          ((-1 : ℤˣ) • x - x).val.val = (-2 : ℚ) * x.val.val := fun x ↦ by
        change ((-1 : ℤ) : ℚ) * x.val.val - x.val.val = (-2 : ℚ) * x.val.val; push_cast; ring
      refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
      · apply PullbackAction.ext; apply CharRatWrap.ext
        have h0 := congrArg (fun z : PullbackAction ι' W ↦ z.val.val) h
        rw [hact, hact] at h0; exact mul_left_cancel₀ (by norm_num : (-2 : ℚ) ≠ 0) h0
      · refine ⟨PullbackAction.of ⟨(-2 : ℚ)⁻¹ * y.val.val⟩,
          PullbackAction.ext <| CharRatWrap.ext ?_⟩
        change ((-1 : ℤ) : ℚ) * ((-2 : ℚ)⁻¹ * y.val.val) - (-2 : ℚ)⁻¹ * y.val.val = y.val.val
        push_cast; ring
    have hur : unramifiedH1 ℚ ι' W = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [mem_unramifiedH1_iff]
      have hbot := firstCohomology_eq_bot_of_central_aut ℚ (-1 : ℤˣ) hcent hbijW
      exact (Submodule.mem_bot ℚ).mp ((eq_bot_iff.mp hbot) Submodule.mem_top)
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, F',
      ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg CharRatWrap.val h)⟩⟩,
      hur, top_le_iff.mp (hur ▸ unramifiedH1_le_greenbergOrdinaryH1 ℚ ι' F')⟩

end OrdinaryWitness

/-! ### Section 3: Closed Exact Categories of Representations -/

/-- Bundled `k`-linear `G`-representation object in universe `u`. -/
structure RepObj.{u} (k G : Type*) [Field k] [Group G] where
  /-- Underlying `k`-vector space carrying the `G`-action. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `k`-vector space structure on `carrier`. -/
  [module : Module k carrier]
  /-- Group action of `G` on `carrier`. -/
  [distribMulAction : DistribMulAction G carrier]
  /-- Commutativity of `G`-action and `k`-scalars on `carrier`. -/
  [smulCommClass : SMulCommClass G k carrier]

/-- A closed exact category of `k`-linear `G`-representations, closed under `G`-equivariant
equivalences, `G`-stable subrepresentations, quotients, binary direct sums, and `PUnit`. -/
structure ExactRepCategory.{u} (k G : Type*) [Field k] [Group G] where
  /-- Set of `k[G]`-representation objects in universe `u` belonging to the category. -/
  carrier : Set (RepObj.{u} k G)
  /-- Closure under `G`-equivariant `k`-linear equivalences. -/
  mem_of_equiv : ∀ {V W : Type u} [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] [AddCommGroup W] [Module k W] [DistribMulAction G W]
    [SMulCommClass G k W] (e : V ≃ₗ[k] W), (∀ (g : G) (v : V), e (g • v) = g • e v) →
    RepObj.mk V ∈ carrier → RepObj.mk W ∈ carrier
  /-- Closure under `G`-stable `k`-submodules. -/
  mem_sub : ∀ {V : Type u} [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] (S : OrdinaryFiltration k G V),
    RepObj.mk V ∈ carrier → RepObj.mk (SubRep S) ∈ carrier
  /-- Closure under `G`-equivariant quotients. -/
  mem_quot : ∀ {V : Type u} [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] (S : OrdinaryFiltration k G V),
    RepObj.mk V ∈ carrier → RepObj.mk (OrdinaryQuotient S) ∈ carrier
  /-- Closure under binary direct sums `V₁ × V₂`. -/
  mem_prod : ∀ {V₁ V₂ : Type u} [AddCommGroup V₁] [Module k V₁] [DistribMulAction G V₁]
    [SMulCommClass G k V₁] [AddCommGroup V₂] [Module k V₂] [DistribMulAction G V₂]
    [SMulCommClass G k V₂],
    RepObj.mk V₁ ∈ carrier → RepObj.mk V₂ ∈ carrier → RepObj.mk (V₁ × V₂) ∈ carrier
  /-- Containment of the zero representation `PUnit`. -/
  mem_punit : RepObj.mk PUnit.{u + 1} ∈ carrier

namespace ExactRepCategory
universe u
variable {k G : Type*} [Field k] [Group G] (C : ExactRepCategory.{u} k G)

/-- Membership predicate `C.mem V` for a `k[G]`-representation `V` in `C`. -/
@[expose] def mem (V : Type u) [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] : Prop :=
  RepObj.mk V ∈ C.carrier

/-- Closure of `C` under `G`-equivariant surjections `f : V →ₗ[k] W`. -/
theorem mem_of_surjective {V W : Type u} [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] [AddCommGroup W] [Module k W] [DistribMulAction G W]
    [SMulCommClass G k W] (f : V →ₗ[k] W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v)
    (hsurj : Function.Surjective f) (hV : C.mem V) : C.mem W := by
  let S : OrdinaryFiltration k G V :=
    { filPlus := LinearMap.ker f
      smul_mem' := fun g v hv ↦ by rw [LinearMap.mem_ker] at hv ⊢; rw [hf, hv, smul_zero] }
  let e₀ : (V ⧸ LinearMap.ker f) ≃ₗ[k] W :=
    (f.quotKerEquivRange).trans
      (LinearEquiv.ofTop (LinearMap.range f) (LinearMap.range_eq_top.mpr hsurj))
  let e : OrdinaryQuotient S ≃ₗ[k] W :=
    { toFun := fun q ↦ e₀ q.val, invFun := fun w ↦ ⟨e₀.symm w⟩,
      left_inv := fun q ↦ OrdinaryQuotient.ext (e₀.symm_apply_apply q.val),
      right_inv := fun w ↦ e₀.apply_symm_apply w,
      map_add' := fun _ _ ↦ map_add e₀ _ _, map_smul' := fun r _ ↦ map_smul e₀ r _ }
  exact C.mem_of_equiv e (fun g q ↦ by
    obtain ⟨v, rfl⟩ := S.toQuotient_surjective q
    rw [← S.toQuotient_smul g v]
    change e₀ (S.toQuotient (g • v)).val = g • e₀ (S.toQuotient v).val
    rw [S.toQuotient_apply_val, S.toQuotient_apply_val]
    exact hf g v) (C.mem_quot S hV)

/-- Closure of `C` under `G`-equivariant injections `f : V →ₗ[k] W`. -/
theorem mem_of_injective {V W : Type u} [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] [AddCommGroup W] [Module k W] [DistribMulAction G W]
    [SMulCommClass G k W] (f : V →ₗ[k] W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v)
    (hinj : Function.Injective f) (hW : C.mem W) : C.mem V := by
  let S : OrdinaryFiltration k G W :=
    { filPlus := LinearMap.range f
      smul_mem' := fun g w hw ↦ by obtain ⟨v, rfl⟩ := hw; exact ⟨g • v, hf g v⟩ }
  let e₀ : V ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hinj
  let e : SubRep S ≃ₗ[k] V :=
    { toFun := fun x ↦ e₀.symm x.val, invFun := fun v ↦ ⟨e₀ v⟩,
      left_inv := fun x ↦ SubRep.ext (e₀.apply_symm_apply x.val),
      right_inv := fun v ↦ e₀.symm_apply_apply v,
      map_add' := fun _ _ ↦ map_add e₀.symm _ _, map_smul' := fun r _ ↦ map_smul e₀.symm r _ }
  exact C.mem_of_equiv e (fun g x ↦ hinj <| by
    have hx : f (e x) = x.val.1 := congrArg Subtype.val (e₀.apply_symm_apply x.val)
    have hgx : f (e (g • x)) = (g • x).val.1 :=
      congrArg Subtype.val (e₀.apply_symm_apply (g • x).val)
    rw [hgx, SubRep.val_smul_group, ← hx, hf]) (C.mem_sub S hW)
end ExactRepCategory

end NumberTheory.CrystallineGMASelmerFitting
