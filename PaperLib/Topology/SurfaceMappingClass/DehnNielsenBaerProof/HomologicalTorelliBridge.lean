module

public import PaperLib.Topology.SurfaceMappingClass.TorelliCongruence
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import PaperLib.Topology.SurfaceMappingClass.DeckMappingClass
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Outer Abelianization Transfer and Homological Torelli Bridge for Closed Surfaces

Under standard Lean axioms, group-theoretic transfer lemmas for
`MulAut.OutAut.toAbelianizationAut` and topological
fundamental-group / homological Torelli bridges for closed orientable surfaces of positive genus,
supporting the assembly of `Homeomorph.MappingClassGroup.torelli_isMulTorsionFree` without circular
imports through `DehnNielsenBaer`:

1. **Outer abelianization transfer** (`namespace MulAut.OutAut`):
   - `toAbelianizationAut_congr`, `mem_ker_toAbelianizationAut_congr_iff`, and
     `isMulTorsionFree_ker_toAbelianizationAut_comp_of_injective` transport the abelianization
     representation and torsion-freeness of its kernel across group isomorphisms and injective
     outer representations.
2. **Homological Torelli homeomorphism transport and Dehn--Nielsen--Baer equivalence**
   (`namespace Homeomorph.MappingClassGroup`):
   - `map_congr_homologicalTorelliSubgroup` and `mem_homologicalTorelliSubgroup_congr_iff`
     transport `homologicalTorelliSubgroup` across homeomorphisms;
   - `homologicalTorelliMulEquivOfBijective` identifies `homologicalTorelliSubgroup x₀` with
     `(MulAut.OutAut.toAbelianizationAut G).ker` whenever `toOutFundamentalGroup x₀` is bijective
     and `FundamentalGroup X x₀ ≃* G`.
3. **Closed-surface fundamental-group marking** (`namespace Homeomorph.MappingClassGroup`):
   - `exists_surfaceGroupOrientableZeroMulEquiv_of_closedSurface` produces `g ≥ 1` and a group
     isomorphism `FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0` for every closed
     oriented topological `2`-manifold `S` of genus at least `1`.

## Main declarations

- `MulAut.OutAut.toAbelianizationAut_congr`,
  `MulAut.OutAut.mem_ker_toAbelianizationAut_congr_iff`,
  `MulAut.OutAut.isMulTorsionFree_ker_toAbelianizationAut_comp_of_injective`
- `Homeomorph.MappingClassGroup.map_congr_homologicalTorelliSubgroup`,
  `Homeomorph.MappingClassGroup.mem_homologicalTorelliSubgroup_congr_iff`,
  `Homeomorph.MappingClassGroup.homologicalTorelliMulEquivOfBijective`,
  `Homeomorph.MappingClassGroup.homologicalTorelliMulEquivOfBijective_def`,
  `Homeomorph.MappingClassGroup.coe_homologicalTorelliMulEquivOfBijective_apply`,
  `toOutFundamentalGroup_coe_homologicalTorelliMulEquivOfBijective_symm_apply`
- `Homeomorph.MappingClassGroup.exists_surfaceGroupOrientableZeroMulEquiv_of_closedSurface`
-/

public section

/-! ### 1. Outer Abelianization Transfer Across Group Isomorphisms -/

namespace MulAut.OutAut

section AbelianizationCongr

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Intertwining of `MulAut.OutAut.toAbelianizationAut` with `MulAut.OutAut.congr` and
`MulEquiv.abelianizationCongr` along any group isomorphism `e : G₁ ≃* G₂`. -/
theorem toAbelianizationAut_congr (e : G₁ ≃* G₂) (x : MulAut.OutAut G₁) :
    MulAut.OutAut.toAbelianizationAut G₂ (MulAut.OutAut.congr e x) =
      MulAut.congr e.abelianizationCongr (MulAut.OutAut.toAbelianizationAut G₁ x) := by
  rcases QuotientGroup.mk_surjective x with ⟨φ, rfl⟩
  rw [congr_mk, toAbelianizationAut_mk, toAbelianizationAut_mk]
  apply MulEquiv.toMonoidHom_injective
  apply Group.Abelianization.hom_ext
  ext g
  simp [MulAut.congr_apply, Group.abelianizationCongr_of]

/-- `MulAut.OutAut.congr e` preserves membership in the kernel of
`MulAut.OutAut.toAbelianizationAut`. -/
@[grind =]
theorem mem_ker_toAbelianizationAut_congr_iff (e : G₁ ≃* G₂) (x : MulAut.OutAut G₁) :
    MulAut.OutAut.congr e x ∈ (MulAut.OutAut.toAbelianizationAut G₂).ker ↔
      x ∈ (MulAut.OutAut.toAbelianizationAut G₁).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, toAbelianizationAut_congr]
  exact map_eq_one_iff (MulAut.congr e.abelianizationCongr)
    (MulAut.congr e.abelianizationCongr).injective

end AbelianizationCongr

/-- If `ρ : M →* MulAut.OutAut G₁` is injective, `e : G₁ ≃* G₂` is a group isomorphism, and
`(MulAut.OutAut.toAbelianizationAut G₂).ker` is torsion-free, then the kernel of the composite
abelianization action `(MulAut.OutAut.toAbelianizationAut G₁).comp ρ` is torsion-free. -/
theorem isMulTorsionFree_ker_toAbelianizationAut_comp_of_injective
    {M G₁ G₂ : Type*} [Group M] [Group G₁] [Group G₂]
    {ρ : M →* MulAut.OutAut G₁} (hρ : Function.Injective ρ) (e : G₁ ≃* G₂)
    (htf : IsMulTorsionFree (MulAut.OutAut.toAbelianizationAut G₂).ker) :
    IsMulTorsionFree ((MulAut.OutAut.toAbelianizationAut G₁).comp ρ).ker := by
  let ι : ((MulAut.OutAut.toAbelianizationAut G₁).comp ρ).ker →*
      (MulAut.OutAut.toAbelianizationAut G₂).ker :=
    { toFun := fun m ↦
        ⟨MulAut.OutAut.congr e (ρ m.1),
          (mem_ker_toAbelianizationAut_congr_iff e (ρ m.1)).mpr m.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  have hι : Function.Injective ι := fun a b hab ↦
    Subtype.ext (hρ ((MulAut.OutAut.congr e).injective (congrArg Subtype.val hab)))
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun m hm1 hfin ↦ hm1 (hι ?_)
  rw [map_one]
  by_contra hne
  exact isMulTorsionFree_iff_not_isOfFinOrder.mp htf hne (ι.isOfFinOrder hfin)

end MulAut.OutAut

/-! ### 2. Homological Torelli Transport and Closed-Surface Fundamental-Group Bridge -/

namespace Homeomorph.MappingClassGroup

section HomologicalTorelliTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] [PathConnectedSpace Y]

/-- Conjugation transport `congr e` along `e : X ≃ₜ Y` maps `homologicalTorelliSubgroup (e x₀)`
and `homologicalTorelliSubgroup x₀` bijectively onto one another: `congr e x` lies in
`homologicalTorelliSubgroup (e x₀)` if and only if `x` lies in `homologicalTorelliSubgroup x₀`. -/
@[grind =]
theorem mem_homologicalTorelliSubgroup_congr_iff
    (e : X ≃ₜ Y) (x₀ : X) (x : MappingClassGroup X) :
    congr e x ∈ homologicalTorelliSubgroup (e x₀) ↔ x ∈ homologicalTorelliSubgroup x₀ := by
  rw [homologicalTorelliSubgroup_def, homologicalTorelliSubgroup_def,
    toAbelianizationAut_def, toAbelianizationAut_def,
    MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← congr_homeomorphMulEquiv_toOutFundamentalGroup e x₀ x,
    ← MonoidHom.mem_ker, ← MonoidHom.mem_ker,
    MulAut.OutAut.mem_ker_toAbelianizationAut_congr_iff]

/-- Mapping `homologicalTorelliSubgroup x₀` along `(congr e).toMonoidHom` for a homeomorphism
`e : X ≃ₜ Y` yields `homologicalTorelliSubgroup (e x₀)`. -/
theorem map_congr_homologicalTorelliSubgroup (e : X ≃ₜ Y) (x₀ : X) :
    (homologicalTorelliSubgroup x₀).map (congr e).toMonoidHom =
      homologicalTorelliSubgroup (e x₀) := by
  ext y
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨(congr e).symm y, ?_, (congr e).apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_homologicalTorelliSubgroup_congr_iff e x₀ x).mpr hx
  · rw [← mem_homologicalTorelliSubgroup_congr_iff e x₀ ((congr e).symm y),
      MulEquiv.apply_symm_apply]
    exact hy

end HomologicalTorelliTransport

section HomologicalTorelliEquiv

variable {X G : Type*} [TopologicalSpace X] [PathConnectedSpace X] [Group G] {x₀ : X}

private lemma mem_ker_toAbelianizationAut_congr_of_mem_homologicalTorelli
    (e : FundamentalGroup X x₀ ≃* G) {x : MappingClassGroup X}
    (hx : x ∈ homologicalTorelliSubgroup x₀) :
    MulAut.OutAut.congr e (toOutFundamentalGroup x₀ x) ∈
      (MulAut.OutAut.toAbelianizationAut G).ker := by
  rw [MulAut.OutAut.mem_ker_toAbelianizationAut_congr_iff]
  rwa [homologicalTorelliSubgroup_def, toAbelianizationAut_def, MonoidHom.mem_ker,
    MonoidHom.comp_apply, ← MonoidHom.mem_ker] at hx

/-- Bundled group isomorphism identifying `homologicalTorelliSubgroup x₀` with
`(MulAut.OutAut.toAbelianizationAut G).ker` whenever `toOutFundamentalGroup x₀` is bijective and
`e : FundamentalGroup X x₀ ≃* G` is a fundamental-group isomorphism. -/
noncomputable def homologicalTorelliMulEquivOfBijective
    (hbij : Function.Bijective (toOutFundamentalGroup x₀))
    (e : FundamentalGroup X x₀ ≃* G) :
    homologicalTorelliSubgroup x₀ ≃* (MulAut.OutAut.toAbelianizationAut G).ker where
  toFun x :=
    ⟨MulAut.OutAut.congr e (toOutFundamentalGroup x₀ x.1),
      mem_ker_toAbelianizationAut_congr_of_mem_homologicalTorelli e x.2⟩
  invFun y :=
    ⟨(MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).symm
        ((MulAut.OutAut.congr e).symm y.1), by
      have hy : (MulAut.OutAut.congr e).symm y.1 ∈
          (MulAut.OutAut.toAbelianizationAut (FundamentalGroup X x₀)).ker := by
        rw [← MulAut.OutAut.mem_ker_toAbelianizationAut_congr_iff e,
          (MulAut.OutAut.congr e).apply_symm_apply]
        exact y.2
      rw [homologicalTorelliSubgroup_def, toAbelianizationAut_def, MonoidHom.mem_ker,
        MonoidHom.comp_apply]
      have hval : toOutFundamentalGroup x₀
          ((MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).symm
            ((MulAut.OutAut.congr e).symm y.1)) =
          (MulAut.OutAut.congr e).symm y.1 :=
        (MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).apply_symm_apply _
      rw [hval]
      exact MonoidHom.mem_ker.mp hy⟩
  left_inv x := Subtype.ext <| by
    change (MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).symm
        ((MulAut.OutAut.congr e).symm
          (MulAut.OutAut.congr e (toOutFundamentalGroup x₀ x.1))) = x.1
    rw [(MulAut.OutAut.congr e).symm_apply_apply]
    exact (MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).symm_apply_apply x.1
  right_inv y := Subtype.ext <| by
    change MulAut.OutAut.congr e
      (toOutFundamentalGroup x₀
        ((MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).symm
          ((MulAut.OutAut.congr e).symm y.1))) = y.1
    have hval : toOutFundamentalGroup x₀
        ((MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).symm
          ((MulAut.OutAut.congr e).symm y.1)) =
        (MulAut.OutAut.congr e).symm y.1 :=
      (MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).apply_symm_apply _
    rw [hval, (MulAut.OutAut.congr e).apply_symm_apply]
  map_mul' x₁ x₂ := Subtype.ext (by simp)

/-- Explicit formula for the underlying function of `homologicalTorelliMulEquivOfBijective`
followed by the subgroup inclusion into `MulAut.OutAut G`. -/
theorem homologicalTorelliMulEquivOfBijective_def
    (hbij : Function.Bijective (toOutFundamentalGroup x₀))
    (e : FundamentalGroup X x₀ ≃* G) :
    ((MulAut.OutAut.toAbelianizationAut G).ker.subtype.comp
        (homologicalTorelliMulEquivOfBijective hbij e).toMonoidHom) =
      (MulAut.OutAut.congr e).toMonoidHom.comp
        ((toOutFundamentalGroup x₀).domRestrict (homologicalTorelliSubgroup x₀)) := by
  rfl

/-- Underlying `MulAut.OutAut G` value of `homologicalTorelliMulEquivOfBijective hbij e x`. -/
@[simp, grind =]
theorem coe_homologicalTorelliMulEquivOfBijective_apply
    (hbij : Function.Bijective (toOutFundamentalGroup x₀))
    (e : FundamentalGroup X x₀ ≃* G) (x : homologicalTorelliSubgroup x₀) :
    ((homologicalTorelliMulEquivOfBijective hbij e x : _) : MulAut.OutAut G) =
      MulAut.OutAut.congr e (toOutFundamentalGroup x₀ x.1) := by
  rfl

/-- Applying `toOutFundamentalGroup x₀` to the inverse of `homologicalTorelliMulEquivOfBijective`
recovers `(MulAut.OutAut.congr e).symm y.1`. -/
@[simp, grind =]
theorem toOutFundamentalGroup_coe_homologicalTorelliMulEquivOfBijective_symm_apply
    (hbij : Function.Bijective (toOutFundamentalGroup x₀))
    (e : FundamentalGroup X x₀ ≃* G) (y : (MulAut.OutAut.toAbelianizationAut G).ker) :
    toOutFundamentalGroup x₀
        ((homologicalTorelliMulEquivOfBijective hbij e).symm y : MappingClassGroup X) =
      (MulAut.OutAut.congr e).symm y.1 := by
  exact (MulEquiv.ofBijective (toOutFundamentalGroup x₀) hbij).apply_symm_apply
    ((MulAut.OutAut.congr e).symm y.1)

end HomologicalTorelliEquiv

/-- Every closed, path-connected, homologically orientable Hausdorff topological `2`-manifold `S`
modeled on a `2`-dimensional real normed space `E` with `1 ≤ TauCeti.surfaceGenus S` admits an
integer `g ≥ 1` and a group isomorphism between `FundamentalGroup S x₀` and the closed orientable
surface group `TauCeti.SurfaceGroup.Orientable g 0`. -/
theorem exists_surfaceGroupOrientableZeroMulEquiv_of_closedSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    ∃ g : ℕ, 1 ≤ g ∧
      Nonempty (FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) := by
  rcases exists_torus_or_hyperbolicSurface_homeomorph hE ho hg with ⟨⟨e⟩⟩ | ⟨g, hg2, ⟨e⟩⟩
  · refine ⟨1, le_rfl, ?_⟩
    let ePath := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (e x₀) ((1 : Circle), (1 : Circle)))
    let eProd := (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
      ((Circle.fundamentalGroupMulEquiv 1).prodCongr (Circle.fundamentalGroupMulEquiv 1))
    let eFin2 : Multiplicative ℤ × Multiplicative ℤ ≃* Multiplicative (Fin 2 → ℤ) :=
      { toFun := fun p ↦ Multiplicative.ofAdd (Fin.cons p.1.toAdd (Fin.cons p.2.toAdd Fin.elim0))
        invFun := fun v ↦ (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun _ ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> simp)
        map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> simp) }
    exact ⟨(((FundamentalGroup.homeomorphMulEquiv e x₀).trans ePath).trans eProd).trans
      (eFin2.trans TauCeti.SurfaceGroup.Orientable.torusEquiv.symm)⟩
  · exact ⟨g, Nat.one_le_of_lt hg2, ⟨(FundamentalGroup.homeomorphMulEquiv e x₀).trans
      (TauCeti.UpperHalfPlane.hyperbolicSurfaceFundamentalGroupMulEquiv hg2 (e x₀))⟩⟩

end Homeomorph.MappingClassGroup

end
