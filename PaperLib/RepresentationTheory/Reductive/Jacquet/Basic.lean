module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Normalized Jacquet Modules and Smooth Parabolic Induction: Basic Theory

This module defines the unipotent kernel `Representation.unipotentRad`, the `N`-coinvariant kernel
submodule `Representation.jacquetSubmodule`, the `δ`-normalized Jacquet restriction functor
`Representation.jacquet` and `Representation.IntertwiningMap.jacquetMap`, supercuspidality along
single parabolic projections and indexed families (`Representation.IsSupercuspidalAlong`,
`Representation.IsSupercuspidalFamily`), and `δ`-normalized smooth parabolic induction
(`Representation.smoothParabolicIndSubmodule`, `Representation.smoothParabolicInd`). It also
establishes right-exactness (`Representation.IntertwiningMap.jacquetMap_surjective`) and smoothness
preservation for both parabolic induction (`Representation.isSmooth_smoothParabolicInd`) and
Jacquet restriction (`Representation.IsSmooth.jacquet`).

## Main declarations

* `Representation.unipotentRad`, `Representation.jacquetSubmodule`, `Representation.jacquet`,
  `Representation.IntertwiningMap.jacquetMap`: unipotent kernel inside `G`, `N`-coinvariant kernel
  submodule `V(N)`, `δ`-normalized Jacquet module `V_N`, and functorial action on intertwining
  maps.
* `Representation.IntertwiningMap.jacquetMap_surjective`: preservation of surjective intertwining
  maps by the Jacquet functor over any commutative ring.
* `Representation.IsSupercuspidalAlong`, `Representation.IsSupercuspidalFamily`,
  `Representation.Equiv.isSupercuspidalAlong_iff`,
  `Representation.Equiv.isSupercuspidalFamily_iff`: supercuspidality along a single parabolic
  projection or an indexed family of parabolic projections and its invariance under representation
  equivalence.
* `Representation.smoothParabolicIndSubmodule`, `Representation.smoothParabolicInd`,
  `Representation.isSmooth_smoothParabolicInd`: underlying submodule, `G`-representation, and
  smoothness of `δ`-normalized smooth parabolic induction.
* `Representation.IsSmooth.jacquet`: smoothness preservation of the Jacquet functor under an open
  Levi projection and open character kernel.
-/

public section

namespace Representation

/-! ### Unipotent kernel, normalized Jacquet module, and supercuspidality -/

section JacquetDefs

variable {k G M V V₁ V₂ : Type*} [CommRing k] [Group G] [Group M]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- The unipotent kernel `N = {n ∈ P | π n = 1}` viewed as a subgroup of the ambient group `G`
for a subgroup `P ≤ G` and homomorphism `π : P →* M`. -/
@[expose] def unipotentRad (P : Subgroup G) (π : P →* M) : Subgroup G :=
  π.ker.map P.subtype

/-- Definitional unfolding of `Representation.unipotentRad`. -/
theorem unipotentRad_def (P : Subgroup G) (π : P →* M) :
    unipotentRad P π = π.ker.map P.subtype :=
  rfl

/-- Membership characterization for `Representation.unipotentRad`. -/
@[simp, grind =]
theorem mem_unipotentRad_iff {P : Subgroup G} {π : P →* M} {g : G} :
    g ∈ unipotentRad P π ↔ ∃ h : g ∈ P, π ⟨g, h⟩ = 1 := by
  simp only [unipotentRad, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨p, hp⟩, hker, rfl⟩
    exact ⟨hp, hker⟩
  · rintro ⟨hp, hker⟩
    exact ⟨⟨g, hp⟩, hker, rfl⟩

/-- The unipotent kernel `unipotentRad P π` is contained in the subgroup `P`. -/
theorem unipotentRad_le (P : Subgroup G) (π : P →* M) : unipotentRad P π ≤ P := by
  intro g hg
  obtain ⟨hp, _⟩ := mem_unipotentRad_iff.mp hg
  exact hp

/-- The unipotent kernel `unipotentRad P π` is normalized by every element of `P`. -/
theorem conj_mem_unipotentRad {P : Subgroup G} {π : P →* M} (p : P) {n : G}
    (hn : n ∈ unipotentRad P π) : (p : G) * n * (p : G)⁻¹ ∈ unipotentRad P π := by
  obtain ⟨hnP, hπn⟩ := mem_unipotentRad_iff.mp hn
  refine mem_unipotentRad_iff.mpr ⟨P.mul_mem (P.mul_mem p.2 hnP) (P.inv_mem p.2), ?_⟩
  change π (p * ⟨n, hnP⟩ * p⁻¹) = 1
  simp only [map_mul, map_inv, hπn, mul_one, mul_inv_cancel]

/-- The `N`-coinvariant kernel submodule `V(N) = Span_k {ρ(n)v - v | n ∈ N, v ∈ V}` associated
to `P ≤ G` and `π : P →* M`. -/
@[expose] def jacquetSubmodule (P : Subgroup G) (π : P →* M) (ρ : Representation k G V) :
    Submodule k V :=
  Coinvariants.ker (ρ.comp (unipotentRad P π).subtype)

/-- Definitional unfolding of `Representation.jacquetSubmodule`. -/
theorem jacquetSubmodule_def (P : Subgroup G) (π : P →* M) (ρ : Representation k G V) :
    jacquetSubmodule P π ρ = Coinvariants.ker (ρ.comp (unipotentRad P π).subtype) :=
  rfl

/-- Every difference `ρ(n)v - v` with `n ∈ unipotentRad P π` belongs to `jacquetSubmodule P π ρ`. -/
theorem sub_mem_jacquetSubmodule {P : Subgroup G} {π : P →* M} (ρ : Representation k G V)
    {n : G} (hn : n ∈ unipotentRad P π) (v : V) :
    ρ n v - v ∈ jacquetSubmodule P π ρ :=
  Coinvariants.sub_mem_ker (ρ := ρ.comp (unipotentRad P π).subtype) ⟨n, hn⟩ v

/-- The submodule `jacquetSubmodule P π ρ` is invariant under `ρ(p)` for every `p ∈ P`. -/
theorem ρ_mem_jacquetSubmodule {P : Subgroup G} {π : P →* M} (ρ : Representation k G V)
    (p : P) {v : V} (hv : v ∈ jacquetSubmodule P π ρ) :
    ρ (p : G) v ∈ jacquetSubmodule P π ρ := by
  have hle : jacquetSubmodule P π ρ ≤ (jacquetSubmodule P π ρ).comap (ρ (p : G)) := by
    rw [jacquetSubmodule_def, Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨n, w⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, MonoidHom.comp_apply, Subgroup.coe_subtype]
    have hconj : (p : G) * (n : G) * (p : G)⁻¹ ∈ unipotentRad P π :=
      conj_mem_unipotentRad p n.2
    have heq : ρ (p : G) (ρ (n : G) w) = ρ ((p : G) * (n : G) * (p : G)⁻¹) (ρ (p : G) w) := by
      simp only [map_mul, mul_apply_eq_comp, inv_self_apply]
    rw [heq]
    exact sub_mem_jacquetSubmodule ρ hconj (ρ (p : G) w)
  exact hle hv

private noncomputable def jacquetPAction (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (ρ : Representation k G V) (p : P) :
    Coinvariants (ρ.comp (unipotentRad P π).subtype) →ₗ[k]
      Coinvariants (ρ.comp (unipotentRad P π).subtype) :=
  ((δ (π p))⁻¹ : kˣ) •
    Submodule.mapQ (jacquetSubmodule P π ρ) (jacquetSubmodule P π ρ) (ρ (p : G))
      (fun _ hv ↦ ρ_mem_jacquetSubmodule ρ p hv)

private theorem jacquetPAction_mk (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (ρ : Representation k G V) (p : P) (v : V) :
    jacquetPAction P π δ ρ p (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v) =
      ((δ (π p))⁻¹ : kˣ) •
        Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (p : G) v) :=
  rfl

private theorem jacquetPAction_eq_of_pi_eq {P : Subgroup G} {π : P →* M}
    (δ : M →* kˣ) (ρ : Representation k G V) {p₁ p₂ : P} (h : π p₁ = π p₂) :
    jacquetPAction P π δ ρ p₁ = jacquetPAction P π δ ρ p₂ := by
  apply Coinvariants.hom_ext
  ext v
  simp only [LinearMap.comp_apply, jacquetPAction_mk, h]
  congr 1
  rw [Coinvariants.mk_eq_iff]
  have hmem : (p₂⁻¹ * p₁ : P).1 ∈ unipotentRad P π := by
    refine mem_unipotentRad_iff.mpr ⟨(p₂⁻¹ * p₁).2, ?_⟩
    change π (p₂⁻¹ * p₁) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hdiff : ρ (p₁ : G) v - ρ (p₂ : G) v =
      ρ (p₂ : G) (ρ ((p₂⁻¹ * p₁ : P) : G) v - v) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_sub, map_mul, mul_apply_eq_comp,
      self_inv_apply]
  rw [hdiff]
  exact ρ_mem_jacquetSubmodule ρ p₂ (sub_mem_jacquetSubmodule ρ hmem v)

/-- The `δ`-normalized Jacquet module `r_{P, δ}(ρ)` on `V_N = V / V(N)`, where `π(p) ∈ M` acts on
`v + V(N)` as `δ(π(p))⁻¹ • ρ(p)v + V(N)`. -/
noncomputable def jacquet (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π)
    (δ : M →* kˣ) (ρ : Representation k G V) :
    Representation k M (Coinvariants (ρ.comp (unipotentRad P π).subtype)) where
  toFun m := by
    classical
    exact jacquetPAction P π δ ρ (hπ m).choose
  map_one' := by
    classical
    have h1 : π (hπ 1).choose = π 1 := by rw [(hπ 1).choose_spec, map_one]
    rw [jacquetPAction_eq_of_pi_eq δ ρ h1]
    apply Coinvariants.hom_ext
    ext v
    simp [jacquetPAction_mk]
  map_mul' m₁ m₂ := by
    classical
    let p₁ := (hπ m₁).choose
    let p₂ := (hπ m₂).choose
    have hp : π (hπ (m₁ * m₂)).choose = π (p₁ * p₂) := by
      rw [(hπ (m₁ * m₂)).choose_spec, map_mul, (hπ m₁).choose_spec, (hπ m₂).choose_spec]
    change jacquetPAction P π δ ρ (hπ (m₁ * m₂)).choose =
      (jacquetPAction P π δ ρ p₁).comp (jacquetPAction P π δ ρ p₂)
    rw [jacquetPAction_eq_of_pi_eq δ ρ hp]
    apply Coinvariants.hom_ext
    ext v
    simp only [LinearMap.comp_apply, jacquetPAction_mk, map_mul, LinearMap.map_smul_of_tower,
      Subgroup.coe_mul, mul_apply_eq_comp]
    rw [mul_inv_rev, mul_smul]

/-- Evaluation of the normalized Jacquet action on a coinvariant class. -/
@[simp, grind =]
theorem jacquet_apply_mk (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π)
    (δ : M →* kˣ) (ρ : Representation k G V) (p : P) (v : V) :
    jacquet P π hπ δ ρ (π p) (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v) =
      ((δ (π p))⁻¹ : kˣ) •
        Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (p : G) v) := by
  classical
  have h : π (hπ (π p)).choose = π p := (hπ (π p)).choose_spec
  change jacquetPAction P π δ ρ (hπ (π p)).choose (Coinvariants.mk _ v) = _
  rw [jacquetPAction_eq_of_pi_eq δ ρ h]
  rfl

/-- Definitional characterization of the normalized Jacquet action at `π p`. -/
theorem jacquet_def (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π)
    (δ : M →* kˣ) (ρ : Representation k G V) (p : P) :
    jacquet P π hπ δ ρ (π p) =
      ((δ (π p))⁻¹ : kˣ) •
        Submodule.mapQ (jacquetSubmodule P π ρ) (jacquetSubmodule P π ρ) (ρ (p : G))
          (fun _ hv ↦ ρ_mem_jacquetSubmodule ρ p hv) := by
  apply Coinvariants.hom_ext
  ext v
  exact jacquet_apply_mk P π hπ δ ρ p v

/-- Functoriality of the `δ`-normalized Jacquet module on `G`-equivariant linear maps. -/
@[expose] noncomputable def IntertwiningMap.jacquetMap (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (f : IntertwiningMap ρ₁ ρ₂) :
    IntertwiningMap (jacquet P π hπ δ ρ₁) (jacquet P π hπ δ ρ₂) where
  toLinearMap := Coinvariants.map _ _ (f.res (unipotentRad P π).subtype)
  isIntertwining' m := by
    obtain ⟨p, rfl⟩ := hπ m
    apply Coinvariants.hom_ext
    ext v
    simp only [LinearMap.comp_apply, jacquet_apply_mk, LinearMap.map_smul_of_tower,
      Coinvariants.map_mk, IntertwiningMap.coe_res]
    rw [IntertwiningMap.isIntertwining _ _ f]

/-- Definitional unfolding of the underlying linear map of `IntertwiningMap.jacquetMap`. -/
theorem IntertwiningMap.jacquetMap_def (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (f : IntertwiningMap ρ₁ ρ₂) :
    (f.jacquetMap P π hπ δ).toLinearMap =
      Coinvariants.map (ρ₁.comp (unipotentRad P π).subtype)
        (ρ₂.comp (unipotentRad P π).subtype) (f.res (unipotentRad P π).subtype) :=
  rfl

/-- Evaluation of `IntertwiningMap.jacquetMap` on a coinvariant class. -/
@[simp, grind =]
theorem IntertwiningMap.jacquetMap_mk (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (f : IntertwiningMap ρ₁ ρ₂) (v : V₁) :
    f.jacquetMap P π hπ δ (Coinvariants.mk (ρ₁.comp (unipotentRad P π).subtype) v) =
      Coinvariants.mk (ρ₂.comp (unipotentRad P π).subtype) (f v) := by
  change Coinvariants.map _ _ (f.res (unipotentRad P π).subtype)
      (Coinvariants.mk (ρ₁.comp (unipotentRad P π).subtype) v) = _
  rw [Coinvariants.map_mk, IntertwiningMap.coe_res]

/-- `IntertwiningMap.jacquetMap` preserves the identity intertwining map. -/
@[simp]
theorem IntertwiningMap.jacquetMap_id (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V} :
    (IntertwiningMap.id ρ).jacquetMap P π hπ δ = IntertwiningMap.id (jacquet P π hπ δ ρ) := by
  apply IntertwiningMap.ext
  apply Coinvariants.hom_ext
  ext v
  simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, IntertwiningMap.jacquetMap_mk,
    IntertwiningMap.id_apply]

/-- `IntertwiningMap.jacquetMap` preserves composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.jacquetMap_comp (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {V₃ : Type*} [AddCommGroup V₃] [Module k V₃]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}
    (g : IntertwiningMap ρ₂ ρ₃) (f : IntertwiningMap ρ₁ ρ₂) :
    (g.comp f).jacquetMap P π hπ δ =
      (g.jacquetMap P π hπ δ).comp (f.jacquetMap P π hπ δ) := by
  apply IntertwiningMap.ext
  apply Coinvariants.hom_ext
  ext v
  simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, IntertwiningMap.comp_apply,
    IntertwiningMap.jacquetMap_mk]

/-- Over any commutative ring `k`, the Jacquet functor preserves surjective `G`-equivariant
linear maps. -/
theorem IntertwiningMap.jacquetMap_surjective (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (f : IntertwiningMap ρ₁ ρ₂) (hf : Function.Surjective f) :
    Function.Surjective (f.jacquetMap P π hπ δ) := by
  intro q
  induction q using Coinvariants.induction_on with | h v₂ => ?_
  obtain ⟨v₁, rfl⟩ := hf v₂
  exact ⟨Coinvariants.mk (ρ₁.comp (unipotentRad P π).subtype) v₁,
    f.jacquetMap_mk P π hπ δ v₁⟩

/-- A representation `ρ` of `G` is supercuspidal along `(P, π)` if its `N`-coinvariant module
`V_N` vanishes (equivalently `V(N) = V`). -/
def IsSupercuspidalAlong (P : Subgroup G) (π : P →* M) (ρ : Representation k G V) : Prop :=
  Subsingleton (Coinvariants (ρ.comp (unipotentRad P π).subtype))

/-- Defining equivalence for `Representation.IsSupercuspidalAlong`. -/
@[simp, grind =]
theorem isSupercuspidalAlong_iff {P : Subgroup G} {π : P →* M} {ρ : Representation k G V} :
    ρ.IsSupercuspidalAlong P π ↔
      Subsingleton (Coinvariants (ρ.comp (unipotentRad P π).subtype)) :=
  Iff.rfl

/-- A representation is supercuspidal along `(P, π)` if and only if `jacquetSubmodule P π ρ = ⊤`. -/
theorem isSupercuspidalAlong_iff_jacquetSubmodule_eq_top (P : Subgroup G) (π : P →* M)
    (ρ : Representation k G V) :
    ρ.IsSupercuspidalAlong P π ↔ jacquetSubmodule P π ρ = ⊤ := by
  rw [isSupercuspidalAlong_iff, jacquetSubmodule_def, Submodule.eq_top_iff']
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · rw [← Coinvariants.mk_eq_zero]
    exact @Subsingleton.elim _ h _ _
  · induction x using Coinvariants.induction_on with | h vx => ?_
    induction y using Coinvariants.induction_on with | h vy => ?_
    rw [Coinvariants.mk_eq_iff]
    exact h (vx - vy)

/-- Supercuspidality along `(P, π)` transfers along equivalences of representations. -/
theorem IsSupercuspidalAlong.of_equiv {P : Subgroup G} {π : P →* M}
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (h : ρ₁.IsSupercuspidalAlong P π) (e : ρ₁.Equiv ρ₂) :
    ρ₂.IsSupercuspidalAlong P π := by
  rw [isSupercuspidalAlong_iff] at h ⊢
  let f := Coinvariants.map (ρ₁.comp (unipotentRad P π).subtype)
    (ρ₂.comp (unipotentRad P π).subtype)
    (e.toIntertwiningMap.res (unipotentRad P π).subtype)
  have hf : Function.Surjective f := by
    intro q
    induction q using Coinvariants.induction_on with | h v₂ => ?_
    refine ⟨Coinvariants.mk _ (e.symm v₂), ?_⟩
    rw [Coinvariants.map_mk, IntertwiningMap.coe_res, Equiv.coe_toIntertwiningMap,
      e.apply_symm_apply]
  exact hf.subsingleton

/-- Equivalent representations are simultaneously supercuspidal along `(P, π)`. -/
theorem Equiv.isSupercuspidalAlong_iff {P : Subgroup G} {π : P →* M}
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    ρ₁.IsSupercuspidalAlong P π ↔ ρ₂.IsSupercuspidalAlong P π :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- A representation `ρ` of `G` is supercuspidal with respect to an indexed family
`{(P_i, M_i, π_i)}_{i ∈ I}` of parabolic projections if `V_{N_i} = 0` for every `i ∈ I`. -/
def IsSupercuspidalFamily {ι : Type*} (P : ι → Subgroup G) {M : ι → Type*}
    [∀ i, Group (M i)] (π : ∀ i, P i →* M i) (ρ : Representation k G V) : Prop :=
  ∀ i : ι, ρ.IsSupercuspidalAlong (P i) (π i)

/-- Defining equivalence for `Representation.IsSupercuspidalFamily`. -/
@[simp, grind =]
theorem isSupercuspidalFamily_iff {ι : Type*} {P : ι → Subgroup G} {M : ι → Type*}
    [∀ i, Group (M i)] {π : ∀ i, P i →* M i} {ρ : Representation k G V} :
    ρ.IsSupercuspidalFamily P π ↔ ∀ i : ι, ρ.IsSupercuspidalAlong (P i) (π i) :=
  Iff.rfl

/-- Family supercuspidality transfers along equivalences of representations. -/
theorem IsSupercuspidalFamily.of_equiv {ι : Type*} {P : ι → Subgroup G} {M : ι → Type*}
    [∀ i, Group (M i)] {π : ∀ i, P i →* M i}
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (h : ρ₁.IsSupercuspidalFamily P π) (e : ρ₁.Equiv ρ₂) :
    ρ₂.IsSupercuspidalFamily P π :=
  fun i ↦ (h i).of_equiv e

/-- Equivalent representations are simultaneously supercuspidal relative to `(P, π)`. -/
theorem Equiv.isSupercuspidalFamily_iff {ι : Type*} {P : ι → Subgroup G} {M : ι → Type*}
    [∀ i, Group (M i)] {π : ∀ i, P i →* M i}
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    ρ₁.IsSupercuspidalFamily P π ↔ ρ₂.IsSupercuspidalFamily P π :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end JacquetDefs

/-! ### Smooth parabolic induction -/

section SmoothParabolicIndSubmodule

variable {k G M W : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [Group M] [AddCommGroup W] [Module k W]

/-- The `k`-submodule of `G → W` underlying the `δ`-normalized smooth parabolically induced
representation `Ind_{P, δ}^{sm}(σ)`, consisting of right-smooth functions transforming on the left
by `f(p g) = δ(π(p)) • σ(π(p))(f(g))`. -/
@[expose] def smoothParabolicIndSubmodule (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (σ : Representation k M W) : Submodule k (G → W) where
  carrier :=
    {f : G → W |
      (∀ (p : P) (g : G), f ((p : G) * g) = (δ (π p) : kˣ) • σ (π p) (f g)) ∧
        ∃ K : OpenSubgroup G, ∀ x ∈ K, ∀ g : G, f (g * x) = f g}
  zero_mem' := ⟨fun _ _ ↦ by simp, ⊤, fun _ _ _ ↦ rfl⟩
  add_mem' {f₁ f₂} := by
    rintro ⟨hL₁, K₁, hR₁⟩ ⟨hL₂, K₂, hR₂⟩
    refine ⟨fun p g ↦ ?_, K₁ ⊓ K₂, fun x hx g ↦ ?_⟩
    · simp only [Pi.add_apply, hL₁ p g, hL₂ p g, map_add, smul_add]
    · simp only [Pi.add_apply, hR₁ x hx.1 g, hR₂ x hx.2 g]
  smul_mem' c f := by
    rintro ⟨hL, K, hR⟩
    refine ⟨fun p g ↦ ?_, K, fun x hx g ↦ ?_⟩
    · simp only [Pi.smul_apply, hL p g, LinearMap.map_smul]
      exact smul_comm c (δ (π p)) (σ (π p) (f g))
    · simp only [Pi.smul_apply, hR x hx g]

/-- Definitional unfolding of the carrier of `Representation.smoothParabolicIndSubmodule`. -/
theorem smoothParabolicIndSubmodule_def (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (σ : Representation k M W) :
    (smoothParabolicIndSubmodule P π δ σ : Set (G → W)) =
      {f : G → W |
        (∀ (p : P) (g : G), f ((p : G) * g) = (δ (π p) : kˣ) • σ (π p) (f g)) ∧
          ∃ K : OpenSubgroup G, ∀ x ∈ K, ∀ g : G, f (g * x) = f g} :=
  rfl

/-- Membership characterization for `Representation.smoothParabolicIndSubmodule`. -/
@[simp, grind =]
theorem mem_smoothParabolicIndSubmodule_iff {P : Subgroup G} {π : P →* M} {δ : M →* kˣ}
    {σ : Representation k M W} {f : G → W} :
    f ∈ smoothParabolicIndSubmodule P π δ σ ↔
      (∀ (p : P) (g : G), f ((p : G) * g) = (δ (π p) : kˣ) • σ (π p) (f g)) ∧
        ∃ K : OpenSubgroup G, ∀ x ∈ K, ∀ g : G, f (g * x) = f g :=
  Iff.rfl

end SmoothParabolicIndSubmodule

section SmoothParabolicInd

variable {k G M W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [AddCommGroup W] [Module k W]

/-- Right translation by any `g₀ : G` preserves `smoothParabolicIndSubmodule P π δ σ`. -/
theorem rightTranslate_mem_smoothParabolicIndSubmodule (P : Subgroup G) (π : P →* M)
    (δ : M →* kˣ) (σ : Representation k M W) (g₀ : G) {f : G → W}
    (hf : f ∈ smoothParabolicIndSubmodule P π δ σ) :
    (fun g ↦ f (g * g₀)) ∈ smoothParabolicIndSubmodule P π δ σ := by
  obtain ⟨hL, K, hR⟩ := hf
  refine ⟨fun p g ↦ ?_,
    K.comap (MulAut.conj g₀⁻¹) (IsTopologicalGroup.continuous_conj g₀⁻¹), fun x hx g ↦ ?_⟩
  · change f ((p : G) * g * g₀) = (δ (π p) : kˣ) • σ (π p) (f (g * g₀))
    rw [mul_assoc, hL p (g * g₀)]
  · change f (g * x * g₀) = f (g * g₀)
    have hconj : g₀⁻¹ * x * g₀ ∈ K := by
      change (MulAut.conj g₀⁻¹ : G →* G) x ∈ K at hx
      simpa [MulAut.conj_apply] using hx
    have hmul : g * x * g₀ = g * g₀ * (g₀⁻¹ * x * g₀) := by group
    rw [hmul, hR _ hconj (g * g₀)]

/-- The `δ`-normalized smooth parabolically induced representation `Ind_{P, δ}^{sm}(σ)` of `G`
on `smoothParabolicIndSubmodule P π δ σ`, acting by right translation `(g₀ • f)(g) = f(g * g₀)`. -/
@[expose] def smoothParabolicInd (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (σ : Representation k M W) :
    Representation k G (smoothParabolicIndSubmodule P π δ σ) where
  toFun g₀ :=
    { toFun f := ⟨fun g ↦ (f : G → W) (g * g₀),
        rightTranslate_mem_smoothParabolicIndSubmodule P π δ σ g₀ f.2⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by
    ext f g
    change (f : G → W) (g * 1) = (f : G → W) g
    rw [mul_one]
  map_mul' g₁ g₂ := by
    ext f g
    change (f : G → W) (g * (g₁ * g₂)) = (f : G → W) (g * g₁ * g₂)
    rw [mul_assoc]

/-- Definitional unfolding of `Representation.smoothParabolicInd` on functions `G → W`. -/
theorem smoothParabolicInd_def (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (σ : Representation k M W) (g₀ : G) (f : smoothParabolicIndSubmodule P π δ σ) :
    (smoothParabolicInd P π δ σ g₀ f : G → W) = fun g ↦ (f : G → W) (g * g₀) :=
  rfl

/-- Pointwise evaluation of the right-translation action in `Representation.smoothParabolicInd`. -/
@[simp, grind =]
theorem coe_smoothParabolicInd_apply (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (σ : Representation k M W) (g₀ : G) (f : smoothParabolicIndSubmodule P π δ σ) (g : G) :
    (smoothParabolicInd P π δ σ g₀ f : G → W) g = (f : G → W) (g * g₀) :=
  rfl

/-- For every representation `σ` of `M`, the smooth parabolically induced representation
`smoothParabolicInd P π δ σ` is a smooth representation of `G`. -/
theorem isSmooth_smoothParabolicInd (P : Subgroup G) (π : P →* M) (δ : M →* kˣ)
    (σ : Representation k M W) :
    (smoothParabolicInd P π δ σ).IsSmooth := by
  rw [isSmooth_iff]
  intro f
  obtain ⟨_, K, hR⟩ := f.2
  refine ⟨K, fun x hx ↦ Subtype.ext (funext fun g ↦ ?_)⟩
  exact hR x hx g

end SmoothParabolicInd

/-! ### Smoothness preservation of Jacquet restriction -/

section JacquetSmoothness

variable {k G M V : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [Group M] [TopologicalSpace M] [AddCommGroup V] [Module k V]

/-- If `π : P →* M` is an open map for the subspace topology on `P` and `δ.ker` is open in `M`,
then `jacquet P π hπ δ ρ` is a smooth representation of `M` whenever `ρ` is a smooth
representation of `G`. -/
theorem IsSmooth.jacquet {P : Subgroup G} {π : P →* M} (hπ : Function.Surjective π)
    (hπ_open : IsOpenMap π) {δ : M →* kˣ} (hδ_open : IsOpen (δ.ker : Set M))
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    (Representation.jacquet P π hπ δ ρ).IsSmooth := by
  rw [isSmooth_iff]
  intro q
  induction q using Coinvariants.induction_on with | h v => ?_
  obtain ⟨U, hU⟩ := isSmooth_iff.mp hρ v
  let UP : OpenSubgroup P := U.comap P.subtype continuous_subtype_val
  let πUP : OpenSubgroup M :=
    { toSubgroup := UP.toSubgroup.map π
      isOpen' := hπ_open _ UP.isOpen }
  let Kδ : OpenSubgroup M := ⟨δ.ker, hδ_open⟩
  refine ⟨πUP ⊓ Kδ, fun m hm ↦ ?_⟩
  rcases hm with ⟨⟨p, hpU, rfl⟩, hmδ⟩
  have hδp : δ (π p) = 1 := hmδ
  rw [jacquet_apply_mk, hδp, inv_one, one_smul, hU p.1 hpU]

end JacquetSmoothness

end Representation
