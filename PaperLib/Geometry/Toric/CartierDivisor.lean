module

public import PaperLib.Geometry.Toric.SimplicialCone
public import PaperLib.Geometry.Toric.WeilDivisor

/-!
# Compatible Local Characters, Cartier–Weil Comparison, and the Quadric Cone Divisor

For a finite fan `Φ` in an integral lattice `i : N →+ V` (`TauCeti.Toric.Fan i`), this module
develops compatible local character systems on `N_σ`, proves the Cartier–Weil comparison theorem
across arbitrary, regular, simplicial, and full-dimensional fans, and computes the divisor groups
of the singular planar quadric cone fan:

- **Local characters and Cartier isomorphism**: `coneSublattice_mono`, `coneSublatticeInclusion`,
  direct-summand extension `exists_character_restrict_coneSublattice`, and the canonical isomorphism
  `localCharacterGroupEquivCartier : Φ.LocalCharacterGroup ≃+ Φ.cartierSubgroup`.
- **Regularity, simplicial `ℚ`-Cartier finiteness, and Picard torsion-freeness**: Cartier–Weil
  equality (`IsRegular.isCartierDivisor`, `IsRegular.picardEquivClass`), cone-multiplicity scaling
  and finite torsion cokernels (`fanMultiplicityProd`, `classQuotientPicardEquiv`), and
  `hasUniqueDiv_toricPicardGroup_of_exists_span_eq_top`.
- **Planar quadric cone divisor computation**: `quadricConeFan` with rays `quadricRay₁` and
  `quadricRay₂`, `isCartierDivisor_quadricConeFan_iff`, `quadricConeClassGroupEquiv`
  (`Cl ≃+ ZMod 2`), and `Subsingleton quadricConeFan.CartierPicardGroup`.

## Main declarations

- `TauCeti.Toric.coneSublattice_mono`, `TauCeti.Toric.coneSublatticeInclusion`,
  `TauCeti.Toric.exists_character_restrict_coneSublattice`,
  `TauCeti.Toric.Fan.IsCompatibleLocalCharacter`, `TauCeti.Toric.Fan.localCharacterSubgroup`,
  `TauCeti.Toric.Fan.LocalCharacterGroup`, `TauCeti.Toric.Fan.localCharacterGroupEquivCartier`.
- `TauCeti.Toric.Fan.IsRegular.isCartierDivisor`,
  `TauCeti.Toric.Fan.IsRegular.cartierSubgroup_eq_top`,
  `TauCeti.Toric.Fan.IsRegular.picardEquivClass`, `TauCeti.Toric.Fan.fanMultiplicityProd`,
  `TauCeti.Toric.Fan.IsSimplicial.fanMultiplicityProd_nsmul_mem_cartierSubgroup`,
  `TauCeti.Toric.Fan.IsSimplicial.finite_quotient_cartierSubgroup`,
  `TauCeti.Toric.Fan.classQuotientPicardEquiv`,
  `TauCeti.Toric.Fan.IsSimplicial.finite_quotient_picardRange`,
  `TauCeti.Toric.Fan.hasUniqueDiv_toricPicardGroup_of_exists_span_eq_top`.
- `TauCeti.Toric.Fan.quadricConeFan`, `TauCeti.Toric.Fan.quadricRay₁`,
  `TauCeti.Toric.Fan.quadricRay₂`, `TauCeti.Toric.Fan.isCartierDivisor_quadricConeFan_iff`,
  `TauCeti.Toric.Fan.quadricConeClassGroupEquiv`,
  `TauCeti.Toric.Fan.subsingleton_toricPicardGroup_quadricConeFan`.
-/

public section

namespace TauCeti.Toric

/-! ### 1. Cone sublattice monotonicity and direct-summand character extension -/

section ConeSublattice

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Monotonicity of the saturated cone sublattice `N_σ`: if `τ ≤ σ`, then `N_τ ≤ N_σ`. -/
theorem coneSublattice_mono {σ τ : PointedCone ℝ V} (h : τ ≤ σ) :
    coneSublattice i τ ≤ coneSublattice i σ :=
  fun _ hn ↦ mem_coneSublattice.2 (Submodule.span_mono h (mem_coneSublattice.1 hn))

/-- The canonical additive homomorphism `N_τ →+ N_σ` induced by a cone inclusion `τ ≤ σ`. -/
def coneSublatticeInclusion {σ τ : PointedCone ℝ V} (h : τ ≤ σ) :
    coneSublattice i τ →+ coneSublattice i σ :=
  AddSubgroup.inclusion (coneSublattice_mono h)

/-- Definitional unfolding of `coneSublatticeInclusion` as `AddSubgroup.inclusion`. -/
theorem coneSublatticeInclusion_def {σ τ : PointedCone ℝ V} (h : τ ≤ σ) :
    coneSublatticeInclusion (i := i) h = AddSubgroup.inclusion (coneSublattice_mono h) :=
  (rfl)

/-- The cone-sublattice inclusion `coneSublatticeInclusion h` acts as the identity on underlying
lattice elements. -/
@[simp, grind =]
theorem coe_coneSublatticeInclusion_apply {σ τ : PointedCone ℝ V} (h : τ ≤ σ)
    (x : coneSublattice i τ) :
    (coneSublatticeInclusion h x : N) = x.1 :=
  (rfl)

/-- The cone-sublattice inclusion along `le_refl σ` is the identity homomorphism on `N_σ`. -/
@[simp]
theorem coneSublatticeInclusion_refl (σ : PointedCone ℝ V) :
    coneSublatticeInclusion (i := i) (le_refl σ) = AddMonoidHom.id (coneSublattice i σ) :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- Composition of cone-sublattice inclusions is functorial in cone inclusion. -/
@[simp]
theorem coneSublatticeInclusion_comp {σ τ υ : PointedCone ℝ V}
    (h₁ : τ ≤ σ) (h₂ : υ ≤ τ) :
    (coneSublatticeInclusion (i := i) h₁).comp (coneSublatticeInclusion h₂) =
      coneSublatticeInclusion (h₂.trans h₁) :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- Every character `ℓ : N_σ →+ ℤ` on the saturated cone sublattice of a pointed cone `σ` in
an integral lattice `(N, V, i)` extends to a global character `m : N →+ ℤ`, because `N ⧸ N_σ`
is free over `ℤ` (`free_quotient_coneSublattice`) and therefore projective. -/
theorem exists_character_restrict_coneSublattice (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) (ℓ : coneSublattice i σ →+ ℤ) :
    ∃ m : N →+ ℤ, ∀ x : coneSublattice i σ, m x.1 = ℓ x := by
  let _ := hi.finite
  let q := (QuotientAddGroup.mk' (coneSublattice i σ)).toIntLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (QuotientAddGroup.mk'_surjective (coneSublattice i σ))
  have hs_apply (y : N ⧸ coneSublattice i σ) : q (s y) = y := LinearMap.congr_fun hs y
  have hmem (n : N) : n - s (q n) ∈ coneSublattice i σ := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change q (n - s (q n)) = 0
    rw [map_sub, hs_apply, sub_self]
  let proj : N →+ coneSublattice i σ :=
    { toFun := fun n ↦ ⟨n - s (q n), hmem n⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel) }
  refine ⟨ℓ.comp proj, fun x ↦ ?_⟩
  have hqx : q x.1 = 0 := (QuotientAddGroup.eq_zero_iff x.1).2 x.2
  have hproj : proj x.1 = x := Subtype.ext (by simp [proj, hqx])
  simp [hproj]

end ConeSublattice

namespace Fan

/-! ### 2. Compatible local characters and isomorphism with Cartier divisors -/

section LocalCharacter

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- For any ray `ρ` of `Φ` contained in `σ`, its primitive generator belongs to `N_σ`. -/
theorem rayGenerator_mem_coneSublattice (Φ : Fan i) (ρ : Φ.Ray) {σ : PointedCone ℝ V}
    (h : ρ.toCone.1 ≤ σ) :
    Φ.rayGenerator ρ ∈ coneSublattice i σ :=
  mem_coneSublattice.2 (Submodule.subset_span (h (Φ.rayGenerator_mem ρ)))

/-- The primitive generator of a ray `ρ` belongs to its own saturated cone sublattice `N_ρ`. -/
@[grind ←]
theorem rayGenerator_mem_ray_coneSublattice (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.rayGenerator ρ ∈ coneSublattice i ρ.toCone.1 :=
  Φ.rayGenerator_mem_coneSublattice ρ le_rfl

/-- A cone-indexed family of local characters `ℓ : ∀ σ : Φ.cones, N_σ →+ ℤ` is *compatible*
when `ℓ σ` restricts to `ℓ τ` along `N_τ ↪ N_σ` whenever `τ ≤ σ` in `Φ`. -/
def IsCompatibleLocalCharacter (Φ : Fan i)
    (ℓ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ) : Prop :=
  ∀ ⦃σ τ : Φ.cones⦄ (h : τ ≤ σ) (x : coneSublattice i τ.1),
    ℓ σ (coneSublatticeInclusion h x) = ℓ τ x

/-- Definitional unfolding of `IsCompatibleLocalCharacter`. -/
theorem isCompatibleLocalCharacter_def (Φ : Fan i)
    (ℓ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ) :
    Φ.IsCompatibleLocalCharacter ℓ ↔
      ∀ ⦃σ τ : Φ.cones⦄ (h : τ ≤ σ) (x : coneSublattice i τ.1),
        ℓ σ (coneSublatticeInclusion h x) = ℓ τ x :=
  (Iff.rfl)

/-- Elementwise characterization of `IsCompatibleLocalCharacter` in terms of
`coneSublattice_mono`. -/
@[grind =]
theorem isCompatibleLocalCharacter_iff {Φ : Fan i}
    {ℓ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ} :
    Φ.IsCompatibleLocalCharacter ℓ ↔
      ∀ (σ τ : Φ.cones) (h : τ ≤ σ) (x : coneSublattice i τ.1),
        ℓ σ ⟨x.1, coneSublattice_mono h x.2⟩ = ℓ τ x :=
  (Iff.rfl)

/-- The zero family of local characters is compatible. -/
@[simp]
theorem isCompatibleLocalCharacter_zero (Φ : Fan i) : Φ.IsCompatibleLocalCharacter 0 :=
  fun _ _ _ _ ↦ rfl

/-- Sum closure of compatible local character families. -/
theorem IsCompatibleLocalCharacter.add {Φ : Fan i}
    {ℓ₁ ℓ₂ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ}
    (h₁ : Φ.IsCompatibleLocalCharacter ℓ₁) (h₂ : Φ.IsCompatibleLocalCharacter ℓ₂) :
    Φ.IsCompatibleLocalCharacter (ℓ₁ + ℓ₂) := fun σ τ h x ↦ by
  simp only [Pi.add_apply, AddMonoidHom.add_apply]; rw [h₁ h x, h₂ h x]

/-- Negation closure of compatible local character families. -/
theorem IsCompatibleLocalCharacter.neg {Φ : Fan i}
    {ℓ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ}
    (hℓ : Φ.IsCompatibleLocalCharacter ℓ) :
    Φ.IsCompatibleLocalCharacter (-ℓ) := fun σ τ h x ↦ by
  simp only [Pi.neg_apply, AddMonoidHom.neg_apply]; rw [hℓ h x]

/-- Subtraction closure of compatible local character families. -/
theorem IsCompatibleLocalCharacter.sub {Φ : Fan i}
    {ℓ₁ ℓ₂ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ}
    (h₁ : Φ.IsCompatibleLocalCharacter ℓ₁) (h₂ : Φ.IsCompatibleLocalCharacter ℓ₂) :
    Φ.IsCompatibleLocalCharacter (ℓ₁ - ℓ₂) :=
  sub_eq_add_neg ℓ₁ ℓ₂ ▸ h₁.add h₂.neg

/-- Integer-multiple closure of compatible local character families. -/
theorem IsCompatibleLocalCharacter.zsmul {Φ : Fan i}
    {ℓ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ}
    (hℓ : Φ.IsCompatibleLocalCharacter ℓ) (k : ℤ) :
    Φ.IsCompatibleLocalCharacter (k • ℓ) := fun σ τ h x ↦ by
  simp only [Pi.smul_apply, AddMonoidHom.zsmul_apply]; rw [hℓ h x]

/-- The additive subgroup `𝓛(Φ) ≤ ∏_{σ ∈ Φ} Hom_ℤ(N_σ, ℤ)` of compatible local character
systems on a finite fan `Φ`. -/
def localCharacterSubgroup (Φ : Fan i) :
    AddSubgroup (∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ) where
  carrier := {ℓ | Φ.IsCompatibleLocalCharacter ℓ}
  zero_mem' := Φ.isCompatibleLocalCharacter_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg

/-- Membership in `Φ.localCharacterSubgroup` is equivalent to `Φ.IsCompatibleLocalCharacter`. -/
@[simp, grind =]
theorem mem_localCharacterSubgroup {Φ : Fan i}
    {ℓ : ∀ σ : Φ.cones, coneSublattice i σ.1 →+ ℤ} :
    ℓ ∈ Φ.localCharacterSubgroup ↔ Φ.IsCompatibleLocalCharacter ℓ :=
  (Iff.rfl)

/-- The abelian group `𝓛(Φ)` of compatible local character systems on `Φ`, realized as the
canonical subtype of `localCharacterSubgroup`. -/
abbrev LocalCharacterGroup (Φ : Fan i) : Type _ := Φ.localCharacterSubgroup

private theorem coneSublattice_eq_on_of_eq_on_rays (Φ : Fan i) (σ : Φ.cones)
    (m₁ m₂ : N →+ ℤ)
    (h : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ →
      m₁ (Φ.rayGenerator ρ) = m₂ (Φ.rayGenerator ρ)) :
    ∀ x : coneSublattice i σ.1, m₁ x.1 = m₂ x.1 := by
  have h0 : ∀ y ∈ σ.1, Φ.lattice.realCharacter (m₁ - m₂) y = 0 := by
    have hker : σ.1 ≤ PointedCone.ofSubmodule
        (LinearMap.ker (Φ.lattice.realCharacter (m₁ - m₂))) := by
      rw [← Φ.hull_rayGenerator_eq_cone σ]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      change Φ.lattice.realCharacter (m₁ - m₂) (i (Φ.rayGenerator ρ)) = 0
      rw [Φ.lattice.realCharacter_apply, AddMonoidHom.sub_apply, h ρ hρ, sub_self, Int.cast_zero]
    exact fun y hy ↦ hker hy
  have hle :=
    ((Φ.isToricCone σ.2).rational.forall_realCharacter_eq_zero_iff_coneSublattice_le_ker
      Φ.lattice (m₁ - m₂)).1 h0
  intro x
  have hx := AddMonoidHom.mem_ker.1 (hle x.2)
  rwa [AddMonoidHom.sub_apply, sub_eq_zero] at hx

/-- Evaluating a compatible local character system `ℓ : Φ.LocalCharacterGroup` at
`-ℓ_ρ(u_ρ)` on each ray `ρ : Φ.Ray` yields a torus-invariant Cartier divisor. -/
theorem isCartierDivisor_of_localCharacter (Φ : Fan i) (ℓ : Φ.LocalCharacterGroup) :
    Φ.IsCartierDivisor (fun ρ ↦ -ℓ.1 ρ.toCone ⟨Φ.rayGenerator ρ,
      Φ.rayGenerator_mem_ray_coneSublattice ρ⟩) := by
  refine Φ.isCartierDivisor_iff.2 fun σ hσ ↦ ?_
  let σc : Φ.cones := ⟨σ, hσ⟩
  obtain ⟨m, hm⟩ := exists_character_restrict_coneSublattice Φ.lattice σ (ℓ.1 σc)
  refine ⟨m, fun ρ hρ ↦ ?_⟩
  have hle : ρ.toCone ≤ σc := hρ
  let uρ : coneSublattice i ρ.toCone.1 :=
    ⟨Φ.rayGenerator ρ, Φ.rayGenerator_mem_ray_coneSublattice ρ⟩
  have hcompat : ℓ.1 σc (coneSublatticeInclusion hle uρ) = ℓ.1 ρ.toCone uρ := ℓ.2 hle uρ
  rw [neg_neg, ← hcompat]
  exact hm (coneSublatticeInclusion hle uρ)

/-- The canonical local character on `N_σ` attached to a Cartier divisor `D` on `σ : Φ.cones`,
independent of the choice of Cartier data `m_σ : N →+ ℤ`. -/
noncomputable def IsCartierDivisor.localCharacter {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) (σ : Φ.cones) : coneSublattice i σ.1 →+ ℤ :=
  (hD.exists_character σ).choose.comp (coneSublattice i σ.1).subtype

/-- Any character `m : N →+ ℤ` serving as Cartier data for `D` on `σ` restricts to
`hD.localCharacter σ` on `N_σ`. -/
theorem IsCartierDivisor.localCharacter_eq_of_character {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) (σ : Φ.cones) {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = -D ρ)
    (x : coneSublattice i σ.1) :
    hD.localCharacter σ x = m x.1 := by
  refine coneSublattice_eq_on_of_eq_on_rays Φ σ _ m (fun ρ hρ ↦ ?_) x
  rw [(hD.exists_character σ).choose_spec ρ hρ, hm ρ hρ]

/-- Evaluating the canonical local character of a Cartier divisor `D` on `σ` at the primitive
generator of a ray `ρ ≤ σ` gives `-D ρ`. -/
@[simp, grind =]
theorem IsCartierDivisor.localCharacter_rayGenerator {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) (σ : Φ.cones) (ρ : Φ.Ray) (hρ : ρ.toCone ≤ σ) :
    hD.localCharacter σ
      ⟨Φ.rayGenerator ρ, Φ.rayGenerator_mem_coneSublattice ρ hρ⟩ = -D ρ := by
  obtain ⟨m, hm⟩ := hD.exists_character σ
  rw [hD.localCharacter_eq_of_character σ hm, hm ρ hρ]

/-- The local characters `hD.localCharacter` of a Cartier divisor form a compatible system across
all face inclusions in `Φ`. -/
theorem IsCartierDivisor.isCompatibleLocalCharacter {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) :
    Φ.IsCompatibleLocalCharacter hD.localCharacter := by
  intro σ τ h x
  obtain ⟨mσ, hmσ⟩ := hD.exists_character σ
  rw [hD.localCharacter_eq_of_character σ hmσ,
    hD.localCharacter_eq_of_character τ (fun ρ hρ ↦ hmσ ρ (hρ.trans h))]
  rfl

/-- The canonical group isomorphism `Ψ : 𝓛(Φ) ≃+ CDiv_T(Φ)` between compatible local
character systems on `Φ` and torus-invariant Cartier divisors, evaluating `ℓ` at
`ρ ↦ -ℓ_ρ(u_ρ)`. -/
noncomputable def localCharacterGroupEquivCartier (Φ : Fan i) :
    Φ.LocalCharacterGroup ≃+ Φ.cartierSubgroup where
  toFun ℓ := ⟨fun ρ ↦ -ℓ.1 ρ.toCone ⟨Φ.rayGenerator ρ,
    Φ.rayGenerator_mem_ray_coneSublattice ρ⟩,
    Φ.mem_cartierSubgroup.2 (Φ.isCartierDivisor_of_localCharacter ℓ)⟩
  invFun D := ⟨(Φ.mem_cartierSubgroup.1 D.2).localCharacter,
    (Φ.mem_cartierSubgroup.1 D.2).isCompatibleLocalCharacter⟩
  left_inv ℓ := by
    ext σ x
    obtain ⟨m, hm⟩ := exists_character_restrict_coneSublattice Φ.lattice σ.1 (ℓ.1 σ)
    have hmD : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ →
        m (Φ.rayGenerator ρ) = -(-ℓ.1 ρ.toCone ⟨Φ.rayGenerator ρ,
          Φ.rayGenerator_mem_ray_coneSublattice ρ⟩) := by
      intro ρ hρ
      let uρ : coneSublattice i ρ.toCone.1 :=
        ⟨Φ.rayGenerator ρ, Φ.rayGenerator_mem_ray_coneSublattice ρ⟩
      have hcompat : ℓ.1 σ (coneSublatticeInclusion hρ uρ) = ℓ.1 ρ.toCone uρ :=
        ℓ.2 hρ uρ
      rw [neg_neg, ← hcompat]
      exact hm (coneSublatticeInclusion hρ uρ)
    exact ((Φ.isCartierDivisor_of_localCharacter ℓ).localCharacter_eq_of_character
      σ hmD x).trans (hm x)
  right_inv D := by
    ext ρ
    have hD : Φ.IsCartierDivisor D.1 := Φ.mem_cartierSubgroup.1 D.2
    change -(hD.localCharacter ρ.toCone ⟨Φ.rayGenerator ρ,
      Φ.rayGenerator_mem_ray_coneSublattice ρ⟩) = D.1 ρ
    rw [hD.localCharacter_rayGenerator ρ.toCone ρ le_rfl, neg_neg]
  map_add' ℓ₁ ℓ₂ := by
    ext ρ
    change -(ℓ₁.1 ρ.toCone _ + ℓ₂.1 ρ.toCone _) =
      -ℓ₁.1 ρ.toCone _ + -ℓ₂.1 ρ.toCone _
    abel

/-- Underlying Weil divisor formula for `localCharacterGroupEquivCartier ℓ` at a ray `ρ`. -/
@[simp, grind =]
theorem coe_localCharacterGroupEquivCartier_apply (Φ : Fan i) (ℓ : Φ.LocalCharacterGroup)
    (ρ : Φ.Ray) :
    (Φ.localCharacterGroupEquivCartier ℓ : Φ.ToricWeilDivisor) ρ =
      -ℓ.1 ρ.toCone ⟨Φ.rayGenerator ρ, Φ.rayGenerator_mem_ray_coneSublattice ρ⟩ :=
  (rfl)

/-- Underlying local character on `σ` of `localCharacterGroupEquivCartier.symm D`. -/
@[simp, grind =]
theorem coe_localCharacterGroupEquivCartier_symm_apply (Φ : Fan i) (D : Φ.cartierSubgroup)
    (σ : Φ.cones) :
    (Φ.localCharacterGroupEquivCartier.symm D :
        ∀ τ : Φ.cones, coneSublattice i τ.1 →+ ℤ) σ =
      (Φ.mem_cartierSubgroup.1 D.2).localCharacter σ :=
  (rfl)

/-- Evaluating `localCharacterGroupEquivCartier.symm D` on `N_σ` agrees with any global character
`m : N →+ ℤ` serving as Cartier data for `D` on `σ`. -/
theorem localCharacterGroupEquivCartier_symm_apply_of_character (Φ : Fan i)
    (D : Φ.cartierSubgroup) (σ : Φ.cones) {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = -D.1 ρ)
    (x : coneSublattice i σ.1) :
    (Φ.localCharacterGroupEquivCartier.symm D).1 σ x = m x.1 :=
  (Φ.mem_cartierSubgroup.1 D.2).localCharacter_eq_of_character σ hm x

end LocalCharacter

/-! ### 3. Regularity equality, simplicial `ℚ`-Cartier property, and Picard torsion-freeness -/

section Comparison

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On a regular fan, every torus-invariant Weil divisor is Cartier: on each cone `σ`, the
primitive ray generators extend to a `ℤ`-basis of `N` on which `-D ρ` can be prescribed
freely. -/
theorem IsRegular.isCartierDivisor {Φ : Fan i} (hΦ : Φ.IsRegular) (D : Φ.ToricWeilDivisor) :
    Φ.IsCartierDivisor D := by
  refine Φ.isCartierDivisor_iff.2 fun σ hσ ↦ ?_
  obtain ⟨l, b, hb⟩ := (Φ.isRegular_iff.1 hΦ σ hσ).exists_basis_sum
  let c : ToricRay σ ⊕ Fin l → ℤ :=
    Sum.elim (fun ν ↦ -D (Ray.ofToricRay Φ ⟨σ, hσ⟩ ν)) (fun _ ↦ 0)
  let m : N →+ ℤ := (b.constr ℤ c).toAddMonoidHom
  refine ⟨m, fun ρ hρ ↦ ?_⟩
  let ν : ToricRay σ := ρ.toToricRay Φ ⟨σ, hσ⟩ hρ
  have hbn : b (Sum.inl ν) = Φ.rayGenerator ρ :=
    ((hb ν).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ)).trans
      (Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ ρ hρ)
  have hρeq : Ray.ofToricRay Φ ⟨σ, hσ⟩ ν = ρ :=
    Subtype.ext <| Subtype.ext <| by simp [ν]
  change (b.constr ℤ c) (Φ.rayGenerator ρ) = -D ρ
  rw [← hbn, Module.Basis.constr_basis]
  simp [c, hρeq]

/-- On a regular fan, `CDiv_T(Φ) = Div_T(Φ)` (`cartierSubgroup = ⊤`). -/
theorem IsRegular.cartierSubgroup_eq_top {Φ : Fan i} (hΦ : Φ.IsRegular) :
    Φ.cartierSubgroup = ⊤ :=
  eq_top_iff.2 fun D _ ↦ Φ.mem_cartierSubgroup.2 (hΦ.isCartierDivisor D)

/-- On a regular fan, the canonical injection `picardToClassHom : Pic(Φ) →+ Cl(Φ)` is a group
isomorphism. -/
noncomputable def IsRegular.picardEquivClass {Φ : Fan i} (hΦ : Φ.IsRegular) :
    Φ.CartierPicardGroup ≃+ Φ.WeilClassGroup :=
  AddEquiv.ofBijective Φ.picardToClassHom
    ⟨Φ.picardToClassHom_injective, fun c ↦ by
      obtain ⟨D, rfl⟩ := Φ.mkClassGroup_surjective c
      exact ⟨Φ.mkPicardGroup ⟨D, Φ.mem_cartierSubgroup.2 (hΦ.isCartierDivisor D)⟩,
        Φ.picardToClassHom_mkPicardGroup _⟩⟩

/-- On a regular fan, `picardEquivClass` agrees pointwise with `picardToClassHom`. -/
@[simp, grind =]
theorem IsRegular.picardEquivClass_apply {Φ : Fan i} (hΦ : Φ.IsRegular)
    (x : Φ.CartierPicardGroup) :
    hΦ.picardEquivClass x = Φ.picardToClassHom x :=
  (rfl)

/-- As an additive homomorphism, `picardEquivClass` equals `picardToClassHom`. -/
@[simp, grind =]
theorem IsRegular.coe_picardEquivClass {Φ : Fan i} (hΦ : Φ.IsRegular) :
    (hΦ.picardEquivClass : Φ.CartierPicardGroup →+ Φ.WeilClassGroup) = Φ.picardToClassHom :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- The inverse `picardEquivClass.symm` sends the class of `D` in `Cl(Φ)` to its class in
`Pic(Φ)`. -/
@[simp, grind =]
theorem IsRegular.picardEquivClass_symm_mkClassGroup {Φ : Fan i} (hΦ : Φ.IsRegular)
    (D : Φ.ToricWeilDivisor) :
    hΦ.picardEquivClass.symm (Φ.mkClassGroup D) =
      Φ.mkPicardGroup ⟨D, Φ.mem_cartierSubgroup.2 (hΦ.isCartierDivisor D)⟩ := by
  apply hΦ.picardEquivClass.injective
  rw [AddEquiv.apply_symm_apply, IsRegular.picardEquivClass_apply,
    Φ.picardToClassHom_mkPicardGroup]

/-- The product `∏_{σ ∈ Φ} mult(σ)` of cone multiplicities across all cones of a finite fan
`Φ`. -/
noncomputable def fanMultiplicityProd (Φ : Fan i) : ℕ :=
  let _ := Fintype.ofFinite Φ.cones
  ∏ σ : Φ.cones, coneMultiplicity Φ.lattice (Φ.isToricCone σ.2)

/-- Explicit formula for `fanMultiplicityProd` with respect to any `Fintype Φ.cones` instance. -/
theorem fanMultiplicityProd_def (Φ : Fan i) [Fintype Φ.cones] :
    Φ.fanMultiplicityProd =
      ∏ σ : Φ.cones, coneMultiplicity Φ.lattice (Φ.isToricCone σ.2) := by
  dsimp only [fanMultiplicityProd]; congr!

/-- For a simplicial fan `Φ`, the product `fanMultiplicityProd` of all cone multiplicities is
strictly positive. -/
theorem IsSimplicial.fanMultiplicityProd_pos {Φ : Fan i} (hΦ : Φ.IsSimplicial) :
    0 < Φ.fanMultiplicityProd := by
  let _ := Fintype.ofFinite Φ.cones
  rw [Φ.fanMultiplicityProd_def]
  exact Finset.prod_pos fun σ _ ↦
    (Φ.isSimplicial_iff.1 hΦ σ.1 σ.2).coneMultiplicity_pos Φ.lattice

/-- On a simplicial fan `Φ`, scaling any torus-invariant Weil divisor `D` by `fanMultiplicityProd`
produces a Cartier divisor. -/
theorem IsSimplicial.fanMultiplicityProd_nsmul_isCartierDivisor {Φ : Fan i}
    (hΦ : Φ.IsSimplicial) (D : Φ.ToricWeilDivisor) :
    Φ.IsCartierDivisor (Φ.fanMultiplicityProd • D) := by
  let _ := Fintype.ofFinite Φ.cones
  refine Φ.isCartierDivisor_iff.2 fun σ hσ ↦ ?_
  let σc : Φ.cones := ⟨σ, hσ⟩
  have hsimp : IsSimplicialCone i σ := Φ.isSimplicial_iff.1 hΦ σ hσ
  have hdvd : coneMultiplicity Φ.lattice hsimp.toIsToricCone ∣ Φ.fanMultiplicityProd := by
    rw [Φ.fanMultiplicityProd_def]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σc)
  obtain ⟨q, hq⟩ := hdvd
  let bRay := hsimp.rayBasis Φ.lattice
  let lamLin : raySublattice Φ.lattice hsimp.toIsToricCone →ₗ[ℤ] ℤ :=
    bRay.constr ℤ fun ν ↦ -(q : ℤ) * D (Ray.ofToricRay Φ σc ν)
  let mulHom : coneSublattice i σ →+ raySublattice Φ.lattice hsimp.toIsToricCone :=
    { toFun := fun x ↦ ⟨coneMultiplicity Φ.lattice hsimp.toIsToricCone • x.1,
        hsimp.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice x.1 x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp [smul_add]) }
  obtain ⟨m, hm⟩ := exists_character_restrict_coneSublattice Φ.lattice σ
    (lamLin.toAddMonoidHom.comp mulHom)
  refine ⟨m, fun ρ hρ ↦ ?_⟩
  let ν : ToricRay σ := ρ.toToricRay Φ σc hρ
  have hu_mem : Φ.rayGenerator ρ ∈ coneSublattice i σ :=
    Φ.rayGenerator_mem_coneSublattice ρ hρ
  have hhm := hm ⟨Φ.rayGenerator ρ, hu_mem⟩
  change m (Φ.rayGenerator ρ) = -(Φ.fanMultiplicityProd • D) ρ
  rw [hhm]
  have hpg : primitiveGenerator Φ.lattice hsimp.toIsToricCone ν = Φ.rayGenerator ρ :=
    Φ.primitiveGenerator_toToricRay σc ρ hρ
  have hmul_eq : mulHom ⟨Φ.rayGenerator ρ, hu_mem⟩ =
      coneMultiplicity Φ.lattice hsimp.toIsToricCone • bRay ν := by
    apply Subtype.ext
    change coneMultiplicity Φ.lattice hsimp.toIsToricCone • Φ.rayGenerator ρ = _
    rw [AddSubgroup.coe_nsmul, hsimp.coe_rayBasis_apply, hpg]
  have hρeq : Ray.ofToricRay Φ σc ν = ρ :=
    Subtype.ext <| Subtype.ext <| by simp [ν]
  change lamLin (mulHom ⟨Φ.rayGenerator ρ, hu_mem⟩) = _
  rw [hmul_eq, map_nsmul, Module.Basis.constr_basis, hρeq, Pi.smul_apply, hq]
  simp; ring

/-- On a simplicial fan `Φ`, `Φ.fanMultiplicityProd • D ∈ Φ.cartierSubgroup` for every Weil
divisor `D`. -/
theorem IsSimplicial.fanMultiplicityProd_nsmul_mem_cartierSubgroup {Φ : Fan i}
    (hΦ : Φ.IsSimplicial) (D : Φ.ToricWeilDivisor) :
    Φ.fanMultiplicityProd • D ∈ Φ.cartierSubgroup :=
  Φ.mem_cartierSubgroup.2 (hΦ.fanMultiplicityProd_nsmul_isCartierDivisor D)

/-- Simplicial `ℚ`-Cartier property: on any simplicial fan `Φ`, there exists `k > 0` such that
`k • D ∈ Φ.cartierSubgroup` for every torus-invariant Weil divisor `D`. -/
theorem IsSimplicial.exists_pos_nsmul_mem_cartierSubgroup {Φ : Fan i} (hΦ : Φ.IsSimplicial) :
    ∃ k : ℕ, 0 < k ∧ ∀ D : Φ.ToricWeilDivisor, k • D ∈ Φ.cartierSubgroup :=
  ⟨Φ.fanMultiplicityProd, hΦ.fanMultiplicityProd_pos,
    hΦ.fanMultiplicityProd_nsmul_mem_cartierSubgroup⟩

/-- On a simplicial fan `Φ`, the quotient `Div_T(Φ) ⧸ CDiv_T(Φ)` is annihilated by
`Φ.fanMultiplicityProd`. -/
theorem IsSimplicial.fanMultiplicityProd_nsmul_quotient_cartierSubgroup_eq_zero
    {Φ : Fan i} (hΦ : Φ.IsSimplicial) (x : Φ.ToricWeilDivisor ⧸ Φ.cartierSubgroup) :
    Φ.fanMultiplicityProd • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hΦ.fanMultiplicityProd_nsmul_mem_cartierSubgroup D

/-- On a simplicial fan `Φ`, the quotient `Div_T(Φ) ⧸ CDiv_T(Φ)` is finite. -/
theorem IsSimplicial.finite_quotient_cartierSubgroup {Φ : Fan i} (hΦ : Φ.IsSimplicial) :
    Finite (Φ.ToricWeilDivisor ⧸ Φ.cartierSubgroup) := by
  let k := Φ.fanMultiplicityProd
  have _ : NeZero k := ⟨hΦ.fanMultiplicityProd_pos.ne'⟩
  let f : (Φ.Ray → ZMod k) → Φ.ToricWeilDivisor ⧸ Φ.cartierSubgroup :=
    fun g ↦ QuotientAddGroup.mk (fun ρ ↦ (g ρ).val)
  refine Finite.of_surjective f ?_
  intro x; induction x using QuotientAddGroup.induction_on with
  | H D =>
    refine ⟨fun ρ ↦ (D ρ : ZMod k), ?_⟩
    dsimp only [f]; rw [QuotientAddGroup.eq]
    have hdiv : ∀ ρ : Φ.Ray, (k : ℤ) ∣ (-((D ρ : ZMod k).val : ℤ) + D ρ) :=
      fun ρ ↦ by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).1 ?_
        push_cast
        rw [ZMod.natCast_zmod_val, neg_add_cancel]
    choose q hq using hdiv
    have heq : -(fun ρ ↦ ((D ρ : ZMod k).val : ℤ)) + D = k • (q : Φ.ToricWeilDivisor) := by
      ext ρ; simpa [nsmul_eq_mul] using hq ρ
    rw [heq]
    exact hΦ.fanMultiplicityProd_nsmul_mem_cartierSubgroup q

/-- Canonical third-isomorphism equivalence
`(Cl(Φ) ⧸ im(Pic(Φ) → Cl(Φ))) ≃+ (Div_T(Φ) ⧸ CDiv_T(Φ))` for any finite fan `Φ`. -/
noncomputable def classQuotientPicardEquiv (Φ : Fan i) :
    (Φ.WeilClassGroup ⧸ Φ.picardToClassHom.range) ≃+
      (Φ.ToricWeilDivisor ⧸ Φ.cartierSubgroup) := by
  have hle : Φ.characterDivisorHom.range ≤ Φ.cartierSubgroup := by
    rintro _ ⟨m, rfl⟩
    exact Φ.mem_cartierSubgroup.2 (Φ.isCartierDivisor_characterDivisorHom m)
  have hrange : Φ.picardToClassHom.range =
      Φ.cartierSubgroup.map (QuotientAddGroup.mk' Φ.characterDivisorHom.range) := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨D, rfl⟩ := Φ.mkPicardGroup_surjective y
      exact ⟨D.1, D.2, by rw [Φ.picardToClassHom_mkPicardGroup, Φ.mkClassGroup_def]⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨Φ.mkPicardGroup ⟨D, hD⟩,
        by rw [Φ.picardToClassHom_mkPicardGroup, Φ.mkClassGroup_def]⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hrange).trans
    (QuotientAddGroup.quotientQuotientEquivQuotient Φ.characterDivisorHom.range
      Φ.cartierSubgroup hle)

/-- Forward action of `classQuotientPicardEquiv` on the coset of `[D] ∈ Cl(Φ)`. -/
@[simp, grind =]
theorem classQuotientPicardEquiv_mk_mkClassGroup (Φ : Fan i) (D : Φ.ToricWeilDivisor) :
    Φ.classQuotientPicardEquiv (QuotientAddGroup.mk (Φ.mkClassGroup D)) =
      QuotientAddGroup.mk D := by
  rw [Φ.mkClassGroup_def]; rfl

/-- Inverse action of `classQuotientPicardEquiv` on the coset of `D ∈ Div_T(Φ)`. -/
@[simp, grind =]
theorem classQuotientPicardEquiv_symm_mk (Φ : Fan i) (D : Φ.ToricWeilDivisor) :
    Φ.classQuotientPicardEquiv.symm (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk (Φ.mkClassGroup D) := by
  apply Φ.classQuotientPicardEquiv.injective
  rw [AddEquiv.apply_symm_apply, classQuotientPicardEquiv_mk_mkClassGroup]

/-- On a simplicial fan `Φ`, the cokernel `Cl(Φ) ⧸ im(Pic(Φ) → Cl(Φ))` is annihilated by
`Φ.fanMultiplicityProd`. -/
theorem IsSimplicial.fanMultiplicityProd_nsmul_quotient_picardRange_eq_zero
    {Φ : Fan i} (hΦ : Φ.IsSimplicial)
    (x : Φ.WeilClassGroup ⧸ Φ.picardToClassHom.range) :
    Φ.fanMultiplicityProd • x = 0 := by
  apply Φ.classQuotientPicardEquiv.injective
  rw [map_nsmul, map_zero, hΦ.fanMultiplicityProd_nsmul_quotient_cartierSubgroup_eq_zero]

/-- On a simplicial fan `Φ`, the cokernel `Cl(Φ) ⧸ im(Pic(Φ) → Cl(Φ))` is finite. -/
theorem IsSimplicial.finite_quotient_picardRange {Φ : Fan i} (hΦ : Φ.IsSimplicial) :
    Finite (Φ.WeilClassGroup ⧸ Φ.picardToClassHom.range) :=
  have := hΦ.finite_quotient_cartierSubgroup
  Finite.of_equiv _ Φ.classQuotientPicardEquiv.symm.toEquiv

/-- If a finite fan `Φ` contains a full-dimensional cone (`Submodule.span ℝ σ = ⊤`), then its
Picard group `Pic(Φ)` is torsion-free (`HasUniqueDiv`). -/
theorem hasUniqueDiv_toricPicardGroup_of_exists_span_eq_top (Φ : Fan i)
    (hfull : ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤) :
    HasUniqueDiv Φ.CartierPicardGroup := by
  rw [← Module.isTorsionFree_int_iff_hasUniqueDiv, Module.isTorsionFree_iff_smul_eq_zero]
  intro r x hrx; rw [or_iff_not_imp_left]; intro hr
  obtain ⟨σ₀, hσ₀, hspan₀⟩ := hfull
  obtain ⟨D, rfl⟩ := Φ.mkPicardGroup_surjective x
  rw [← map_zsmul, Φ.mkPicardGroup_eq_zero_iff] at hrx
  obtain ⟨m, hm⟩ := hrx
  have hmD : Φ.characterDivisorHom m = r • D.1 := by simpa using congrArg Subtype.val hm
  obtain ⟨m₀, hm₀⟩ := (Φ.mem_cartierSubgroup.1 D.2).exists_character ⟨σ₀, hσ₀⟩
  have hker : (⟨σ₀, hσ₀⟩ : Φ.cones).1 ≤ PointedCone.ofSubmodule
      (LinearMap.ker (Φ.lattice.realCharacter (r • m₀ + m))) := by
    rw [← Φ.hull_rayGenerator_eq_cone ⟨σ₀, hσ₀⟩]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    change Φ.lattice.realCharacter (r • m₀ + m) (i (Φ.rayGenerator ρ)) = 0
    have hmρ : m (Φ.rayGenerator ρ) = r * D.1 ρ := by simpa [zsmul_eq_mul] using congrFun hmD ρ
    rw [Φ.lattice.realCharacter_apply, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
      hm₀ ρ hρ, hmρ, zsmul_eq_mul]
    push_cast; ring
  have htop : (⊤ : Submodule ℝ V) ≤
      LinearMap.ker (Φ.lattice.realCharacter (r • m₀ + m)) :=
    hspan₀ ▸ Submodule.span_le.2 fun y hy ↦ hker hy
  have hrm0 : r • m₀ + m = 0 := by
    refine Φ.lattice.realCharacter_injective ?_
    ext v; simpa [LinearMap.mem_ker] using htop (trivial : v ∈ (⊤ : Submodule ℝ V))
  have hm_eq : m = -(r • m₀) := eq_neg_of_add_eq_zero_right hrm0
  have hD_eq : D = Φ.principalCartierHom (-m₀) := by
    apply Subtype.ext; ext ρ
    have hmρ : m (Φ.rayGenerator ρ) = r * D.1 ρ := by simpa [zsmul_eq_mul] using congrFun hmD ρ
    rw [hm_eq, AddMonoidHom.neg_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_id] at hmρ
    have hmul : r * (-m₀ (Φ.rayGenerator ρ)) = r * D.1 ρ := by linarith
    rw [Φ.coe_principalCartierHom, Φ.characterDivisorHom_apply, AddMonoidHom.neg_apply]
    exact (mul_left_cancel₀ hr hmul).symm
  rw [hD_eq, Φ.mkPicardGroup_principalCartierHom]

end Comparison

/-! ### 4. Planar quadric cone divisor, class group, and Picard group computation -/

section QuadricCone

/-- The finite fan of faces of the singular planar quadric cone `Cone((1, 0), (1, 2))` in
`ℤ² ⊆ ℝ²`. -/
def quadricConeFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  Fan.ofCone (isIntegralLattice_intCast 2) isSimplicialCone_quadricCone.toIsToricCone

/-- Definitional unfolding of `quadricConeFan` as `Fan.ofCone` of `quadricCone`. -/
theorem quadricConeFan_def :
    quadricConeFan =
      Fan.ofCone (isIntegralLattice_intCast 2) isSimplicialCone_quadricCone.toIsToricCone :=
  (rfl)

/-- `quadricConeFan` is a simplicial fan. -/
theorem isSimplicial_quadricConeFan : quadricConeFan.IsSimplicial :=
  quadricConeFan_def ▸ isSimplicial_ofCone (isIntegralLattice_intCast 2)
    isSimplicialCone_quadricCone

/-- The maximal cone `quadricCone` bundled as an element of `quadricConeFan.cones`. -/
def quadricConeMaxCone : quadricConeFan.cones :=
  ⟨quadricCone, by
    have hmem : quadricCone ∈
        (Fan.ofCone (isIntegralLattice_intCast 2)
          isSimplicialCone_quadricCone.toIsToricCone).cones :=
      (mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl quadricCone)
    rwa [← quadricConeFan_def] at hmem⟩

/-- The underlying pointed cone of `quadricConeMaxCone` is `quadricCone`. -/
@[simp, grind =]
theorem coe_quadricConeMaxCone :
    (quadricConeMaxCone : PointedCone ℝ (Fin 2 → ℝ)) = quadricCone :=
  (rfl)

/-- The first ray `ρ₁ = ℝ_{≥ 0}(1, 0)` of `quadricConeFan`. -/
noncomputable def quadricRay₁ : quadricConeFan.Ray :=
  Ray.ofToricRay quadricConeFan quadricConeMaxCone (quadricToricRayEquiv.symm 0)

/-- The second ray `ρ₂ = ℝ_{≥ 0}(1, 2)` of `quadricConeFan`. -/
noncomputable def quadricRay₂ : quadricConeFan.Ray :=
  Ray.ofToricRay quadricConeFan quadricConeMaxCone (quadricToricRayEquiv.symm 1)

private theorem rayGenerator_ofToricRay_quadric (k : Fin 2) :
    quadricConeFan.rayGenerator
      (Ray.ofToricRay quadricConeFan quadricConeMaxCone (quadricToricRayEquiv.symm k)) =
      quadricGensZ k := by
  let ν : ToricRay quadricConeMaxCone.1 := quadricToricRayEquiv.symm k
  have hEq : ((quadricConeFan.rayEquiv quadricConeMaxCone).symm ν).1 =
      Ray.ofToricRay quadricConeFan quadricConeMaxCone ν :=
    congrArg Subtype.val (quadricConeFan.rayEquiv_symm_apply quadricConeMaxCone ν)
  rw [← hEq, ← quadricConeFan.primitiveGenerator_rayEquiv quadricConeMaxCone,
    Equiv.apply_symm_apply]
  exact (primitiveGenerator_quadricCone (quadricToricRayEquiv.symm k)).trans
    (congrArg quadricGensZ (quadricToricRayEquiv.apply_symm_apply k))

/-- The primitive ray generator of `quadricRay₁` is `(1, 0)`. -/
@[simp, grind =]
theorem rayGenerator_quadricRay₁ : quadricConeFan.rayGenerator quadricRay₁ = ![1, 0] :=
  (rayGenerator_ofToricRay_quadric 0).trans quadricGensZ_zero

/-- The primitive ray generator of `quadricRay₂` is `(1, 2)`. -/
@[simp, grind =]
theorem rayGenerator_quadricRay₂ : quadricConeFan.rayGenerator quadricRay₂ = ![1, 2] :=
  (rayGenerator_ofToricRay_quadric 1).trans quadricGensZ_one

/-- The two rays `quadricRay₁` and `quadricRay₂` of `quadricConeFan` are distinct. -/
theorem quadricRay₁_ne_quadricRay₂ : quadricRay₁ ≠ quadricRay₂ := fun h ↦ by
  have h1 := congrFun (rayGenerator_quadricRay₁.symm.trans
    (congrArg quadricConeFan.rayGenerator h |>.trans rayGenerator_quadricRay₂)) 1
  norm_num at h1

/-- Every ray of `quadricConeFan` is either `quadricRay₁` or `quadricRay₂`. -/
theorem quadricConeFan_ray_eq_or (ρ : quadricConeFan.Ray) :
    ρ = quadricRay₁ ∨ ρ = quadricRay₂ := by
  let τ : PointedCone ℝ (Fin 2 → ℝ) := ρ.toCone.1
  have hmem : τ ∈ quadricConeFan.cones := ρ.toCone.2
  rw [quadricConeFan_def, mem_ofCone_cones] at hmem
  have hle : ρ.toCone ≤ quadricConeMaxCone := hmem.le
  let ν : ToricRay quadricCone := ρ.toToricRay quadricConeFan quadricConeMaxCone hle
  have hρ : ρ = Ray.ofToricRay quadricConeFan quadricConeMaxCone ν :=
    Subtype.ext <| Subtype.ext <| by simp [ν]
  have hν : ν = quadricToricRayEquiv.symm (quadricToricRayEquiv ν) :=
    (quadricToricRayEquiv.symm_apply_apply ν).symm
  rcases Fin.exists_fin_two.1 ⟨quadricToricRayEquiv ν, rfl⟩ with hk | hk
  · left; rw [hρ, hν, hk]; rfl
  · right; rw [hρ, hν, hk]; rfl

/-- A torus-invariant Weil divisor `D` on `quadricConeFan` is principal if and only if
`D quadricRay₁ ≡ D quadricRay₂ (mod 2)`. -/
theorem mem_characterDivisorHom_range_quadricConeFan_iff
    (D : quadricConeFan.ToricWeilDivisor) :
    D ∈ quadricConeFan.characterDivisorHom.range ↔
      (2 : ℤ) ∣ (D quadricRay₁ - D quadricRay₂) := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨-m ![0, 1], ?_⟩
    have h2 : (![1, 2] : Fin 2 → ℤ) = ![1, 0] + (2 : ℕ) • ![0, 1] := by
      ext j; fin_cases j <;> rfl
    rw [quadricConeFan.characterDivisorHom_apply, quadricConeFan.characterDivisorHom_apply,
      rayGenerator_quadricRay₁, rayGenerator_quadricRay₂, h2, map_add, map_nsmul, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  · rintro ⟨k, hk⟩
    let m : (Fin 2 → ℤ) →+ ℤ :=
      D quadricRay₁ • (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom +
        (-k) • (LinearMap.proj (R := ℤ) (1 : Fin 2)).toAddMonoidHom
    refine ⟨m, ?_⟩
    ext ρ; rcases quadricConeFan_ray_eq_or ρ with rfl | rfl
    · simp [m]
    · simp [m]; linarith

/-- A torus-invariant Weil divisor `D` on `quadricConeFan` is Cartier if and only if
`2 ∣ (D quadricRay₁ - D quadricRay₂)`. -/
theorem isCartierDivisor_quadricConeFan_iff (D : quadricConeFan.ToricWeilDivisor) :
    quadricConeFan.IsCartierDivisor D ↔ (2 : ℤ) ∣ (D quadricRay₁ - D quadricRay₂) := by
  constructor
  · intro hD
    obtain ⟨m, hm⟩ := hD.exists_character quadricConeMaxCone
    have hle1 : quadricRay₁.toCone ≤ quadricConeMaxCone :=
      Ray.toCone_ofToricRay_le quadricConeFan quadricConeMaxCone _
    have hle2 : quadricRay₂.toCone ≤ quadricConeMaxCone :=
      Ray.toCone_ofToricRay_le quadricConeFan quadricConeMaxCone _
    have hm1 := hm quadricRay₁ hle1
    have hm2 := hm quadricRay₂ hle2
    rw [rayGenerator_quadricRay₁] at hm1
    rw [rayGenerator_quadricRay₂] at hm2
    have h2 : (![1, 2] : Fin 2 → ℤ) = ![1, 0] + (2 : ℕ) • ![0, 1] := by
      ext j; fin_cases j <;> rfl
    rw [h2, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hm2
    exact ⟨m ![0, 1], by linarith⟩
  · intro hdvd
    obtain ⟨m, rfl⟩ := (mem_characterDivisorHom_range_quadricConeFan_iff D).2 hdvd
    exact quadricConeFan.isCartierDivisor_characterDivisorHom m

/-- On the affine quadric cone fan, a torus-invariant Weil divisor is Cartier if and only if it is
principal. -/
theorem isCartierDivisor_quadricConeFan_iff_mem_characterDivisorHom_range
    (D : quadricConeFan.ToricWeilDivisor) :
    quadricConeFan.IsCartierDivisor D ↔ D ∈ quadricConeFan.characterDivisorHom.range :=
  (isCartierDivisor_quadricConeFan_iff D).trans
    (mem_characterDivisorHom_range_quadricConeFan_iff D).symm

/-- The prime Weil divisor `D₁ = primeWeilDivisor quadricRay₁` on the quadric cone is not
Cartier. -/
theorem not_isCartierDivisor_primeWeilDivisor_quadricRay₁ :
    ¬ quadricConeFan.IsCartierDivisor (quadricConeFan.primeWeilDivisor quadricRay₁) := by
  rw [isCartierDivisor_quadricConeFan_iff, quadricConeFan.primeWeilDivisor_self,
    quadricConeFan.primeWeilDivisor_of_ne quadricRay₁_ne_quadricRay₂.symm]
  norm_num

/-- The prime Weil divisor `D₂ = primeWeilDivisor quadricRay₂` on the quadric cone is not
Cartier. -/
theorem not_isCartierDivisor_primeWeilDivisor_quadricRay₂ :
    ¬ quadricConeFan.IsCartierDivisor (quadricConeFan.primeWeilDivisor quadricRay₂) := by
  rw [isCartierDivisor_quadricConeFan_iff,
    quadricConeFan.primeWeilDivisor_of_ne quadricRay₁_ne_quadricRay₂,
    quadricConeFan.primeWeilDivisor_self]
  norm_num

/-- Explicit principal generator `2 D₁ = div(χ^{(2, -1)})` on `quadricConeFan`. -/
theorem two_nsmul_primeWeilDivisor_quadricRay₁_eq :
    (2 : ℕ) • quadricConeFan.primeWeilDivisor quadricRay₁ =
      quadricConeFan.characterDivisorHom
        ((2 : ℤ) • (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom -
          (LinearMap.proj (R := ℤ) (1 : Fin 2)).toAddMonoidHom) := by
  ext ρ; rcases quadricConeFan_ray_eq_or ρ with rfl | rfl
  · simp
  · simp [quadricConeFan.primeWeilDivisor_of_ne quadricRay₁_ne_quadricRay₂.symm]

/-- Explicit principal generator `2 D₂ = div(χ^{(0, 1)})` on `quadricConeFan`. -/
theorem two_nsmul_primeWeilDivisor_quadricRay₂_eq :
    (2 : ℕ) • quadricConeFan.primeWeilDivisor quadricRay₂ =
      quadricConeFan.characterDivisorHom
        ((LinearMap.proj (R := ℤ) (1 : Fin 2)).toAddMonoidHom) := by
  ext ρ; rcases quadricConeFan_ray_eq_or ρ with rfl | rfl
  · simp [quadricConeFan.primeWeilDivisor_of_ne quadricRay₁_ne_quadricRay₂]
  · simp

/-- Twice `primeWeilDivisor quadricRay₁` is principal (hence Cartier) on `quadricConeFan`. -/
theorem two_nsmul_primeWeilDivisor_quadricRay₁_mem_range :
    (2 : ℕ) • quadricConeFan.primeWeilDivisor quadricRay₁ ∈
      quadricConeFan.characterDivisorHom.range :=
  ⟨_, two_nsmul_primeWeilDivisor_quadricRay₁_eq.symm⟩

/-- Twice `primeWeilDivisor quadricRay₂` is principal (hence Cartier) on `quadricConeFan`. -/
theorem two_nsmul_primeWeilDivisor_quadricRay₂_mem_range :
    (2 : ℕ) • quadricConeFan.primeWeilDivisor quadricRay₂ ∈
      quadricConeFan.characterDivisorHom.range :=
  ⟨_, two_nsmul_primeWeilDivisor_quadricRay₂_eq.symm⟩

private noncomputable def quadricParityHom : quadricConeFan.ToricWeilDivisor →+ ZMod 2 where
  toFun D := ((D quadricRay₁ - D quadricRay₂ : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' D₁ D₂ := by
    simp only [Pi.add_apply]
    push_cast; ring

/-- Explicit group isomorphism `Cl(Φ_{σ₂}) ≃+ ZMod 2` sending `[D]` to
`(D quadricRay₁ - D quadricRay₂ mod 2)`. -/
noncomputable def quadricConeClassGroupEquiv : quadricConeFan.WeilClassGroup ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext D
    rw [mem_characterDivisorHom_range_quadricConeFan_iff, AddMonoidHom.mem_ker]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (D quadricRay₁ - D quadricRay₂) 2).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective quadricParityHom fun z ↦
      ⟨(z.val : ℤ) • quadricConeFan.primeWeilDivisor quadricRay₁, by
        change (((z.val : ℤ) * quadricConeFan.primeWeilDivisor quadricRay₁ quadricRay₁ -
          (z.val : ℤ) * quadricConeFan.primeWeilDivisor quadricRay₁ quadricRay₂ : ℤ) :
            ZMod 2) = z
        rw [quadricConeFan.primeWeilDivisor_self,
          quadricConeFan.primeWeilDivisor_of_ne quadricRay₁_ne_quadricRay₂.symm]
        simp⟩)

/-- Forward formula for `quadricConeClassGroupEquiv` on `[D] ∈ Cl(Φ_{σ₂})`. -/
@[simp, grind =]
theorem quadricConeClassGroupEquiv_mkClassGroup (D : quadricConeFan.ToricWeilDivisor) :
    quadricConeClassGroupEquiv (quadricConeFan.mkClassGroup D) =
      ((D quadricRay₁ - D quadricRay₂ : ℤ) : ZMod 2) := by
  rw [quadricConeFan.mkClassGroup_def]; rfl

/-- Inverse formula for `quadricConeClassGroupEquiv` sending `z : ZMod 2` to `[z.val • D₁]`. -/
@[grind =]
theorem quadricConeClassGroupEquiv_symm_apply (z : ZMod 2) :
    quadricConeClassGroupEquiv.symm z =
      quadricConeFan.mkClassGroup
        ((z.val : ℤ) • quadricConeFan.primeWeilDivisor quadricRay₁) := by
  apply quadricConeClassGroupEquiv.injective
  rw [AddEquiv.apply_symm_apply, quadricConeClassGroupEquiv_mkClassGroup, Pi.smul_apply,
    Pi.smul_apply, quadricConeFan.primeWeilDivisor_self,
    quadricConeFan.primeWeilDivisor_of_ne quadricRay₁_ne_quadricRay₂.symm]
  simp

/-- The Picard group `Pic(Φ_{σ₂})` of the affine planar quadric cone fan is trivial (`0`). -/
scoped instance subsingleton_toricPicardGroup_quadricConeFan :
    Subsingleton quadricConeFan.CartierPicardGroup := by
  refine Subsingleton.intro fun x y ↦ ?_
  obtain ⟨Dx, rfl⟩ := quadricConeFan.mkPicardGroup_surjective x
  obtain ⟨Dy, rfl⟩ := quadricConeFan.mkPicardGroup_surjective y
  have hzero (D : quadricConeFan.cartierSubgroup) : quadricConeFan.mkPicardGroup D = 0 := by
    rw [quadricConeFan.mkPicardGroup_eq_zero_iff]
    obtain ⟨m, hm⟩ := (isCartierDivisor_quadricConeFan_iff_mem_characterDivisorHom_range D.1).1
      (quadricConeFan.mem_cartierSubgroup.1 D.2)
    exact ⟨m, Subtype.ext (by rwa [quadricConeFan.coe_principalCartierHom])⟩
  rw [hzero Dx, hzero Dy]

/-! ### 5. Non-vacuity witnesses for `IsCompatibleLocalCharacter` -/

/-- Positive witness: `quadricConeFan` carries a nonzero compatible local character system
(induced by the first coordinate projection on `ℤ²`). -/
theorem exists_ne_zero_isCompatibleLocalCharacter_quadricConeFan :
    ∃ ℓ : ∀ σ : quadricConeFan.cones,
        coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) σ.1 →+ ℤ,
      ℓ ≠ 0 ∧ quadricConeFan.IsCompatibleLocalCharacter ℓ := by
  let m : (Fin 2 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom
  refine ⟨fun σ ↦ m.comp (coneSublattice _ σ.1).subtype, fun h0 ↦ ?_, fun _ _ _ _ ↦ rfl⟩
  have hray := DFunLike.congr_fun (congrFun h0 quadricRay₁.toCone)
    ⟨_, quadricConeFan.rayGenerator_mem_ray_coneSublattice quadricRay₁⟩
  change m (quadricConeFan.rayGenerator quadricRay₁) = 0 at hray
  rw [rayGenerator_quadricRay₁] at hray
  norm_num [m] at hray

/-- Negative witness: `quadricConeFan` carries an incompatible family of local characters (assigning
`1` on `quadricRay₁` and `0` on `quadricConeMaxCone`). -/
theorem exists_not_isCompatibleLocalCharacter_quadricConeFan :
    ∃ ℓ : ∀ σ : quadricConeFan.cones,
        coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) σ.1 →+ ℤ,
      ¬ quadricConeFan.IsCompatibleLocalCharacter ℓ := by
  classical
  let m : (Fin 2 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom
  let ℓ : ∀ σ : quadricConeFan.cones,
      coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) σ.1 →+ ℤ :=
    fun σ ↦ if σ = quadricConeMaxCone then 0 else m.comp (coneSublattice _ σ.1).subtype
  refine ⟨ℓ, fun hcompat ↦ ?_⟩
  have hle : quadricRay₁.toCone ≤ quadricConeMaxCone :=
    Ray.toCone_ofToricRay_le quadricConeFan quadricConeMaxCone _
  have hne : quadricRay₁.toCone ≠ quadricConeMaxCone := fun heq ↦ by
    have hfin1 := Ray.finrank_span quadricConeFan quadricRay₁
    have hcone : (quadricRay₁.toCone : PointedCone ℝ (Fin 2 → ℝ)) = quadricCone :=
      congrArg Subtype.val heq
    rw [hcone, isSimplicialCone_quadricCone.finrank_span,
      Nat.card_congr quadricToricRayEquiv, Nat.card_fin] at hfin1
    omega
  have hc := hcompat hle ⟨quadricConeFan.rayGenerator quadricRay₁,
    quadricConeFan.rayGenerator_mem_ray_coneSublattice quadricRay₁⟩
  have hℓmax : ℓ quadricConeMaxCone = 0 := by simp [ℓ]
  have hℓray : ℓ quadricRay₁.toCone =
      m.comp (coneSublattice _ quadricRay₁.toCone.1).subtype := by
    simp [ℓ, hne]
  rw [hℓmax, hℓray] at hc
  change (0 : ℤ) = m (quadricConeFan.rayGenerator quadricRay₁) at hc
  rw [rayGenerator_quadricRay₁] at hc
  norm_num [m] at hc

end QuadricCone

end Fan

end TauCeti.Toric
