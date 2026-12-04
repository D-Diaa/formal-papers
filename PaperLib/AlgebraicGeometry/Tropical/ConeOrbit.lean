module

public import PaperLib.AlgebraicGeometry.Tropical.AffineToric
public import TauCeti.Geometry.Convex.Cone.Face.Basic

import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Face Localization Embeddings and Affine Tropical Orbit Stratifications

Building on `PaperLib.AlgebraicGeometry.Tropical.AffineToric`, this module establishes open face
localizations, Kato prime-ideal duality, and the affine orbit–cone correspondence on
`TauCeti.Toric.AffineExtendedTrop (dualSemigroup hi σ)`:

1. **Open face localizations (`TauCeti.Toric.faceExtendedTropMap`)**: for any face `τ.IsFaceOf σ`
   cut out by `m₀ ∈ dualSemigroup hi σ`, restriction `faceExtendedTropMap hi hτσ` is an open
   topological embedding onto `{x | x m₀ ≠ ⊤}`; consequently every face of a lattice-rational cone
   defines an open topological embedding `IsLatticeRational.isOpenEmbedding_faceExtendedTropMap`
   with intrinsic range `{x | ∀ m ∈ S_σ, m_ℝ|_τ = 0 → x m ≠ ⊤}`.
2. **Prime monoid ideals and affine strata**: the order isomorphism `TauCeti.Toric.faceKatoOrderIso`
   between faces `F : σ.Face` and prime monoid ideals in
   `KatoSpectrum (Multiplicative (dualSemigroup hi σ))`, distinguished basepoints
   `TauCeti.Toric.tropDistinguishedPoint`, and the partition of `Trop(S_σ)` into nonempty disjoint
   strata `TauCeti.Toric.tropConeStratum hi F`.
3. **Quotient-space homeomorphisms and closure order**: the `V`-equivariant homeomorphism
   `TauCeti.Toric.tropConeStratumHomeomorph : (V ⧸ Submodule.span ℝ (F : Set V)) ≃ₜ
   tropConeStratum hi F`, the closure formula `closure (tropConeStratum hi F) = ⋃ G ≥ F,
   tropConeStratum hi G`, and the open dense torus embedding `ofVector hi σ` for toric cones.

## Main declarations

- `TauCeti.Toric.faceExtendedTropMap`,
  `TauCeti.Toric.isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq`,
  `TauCeti.Toric.IsLatticeRational.isOpenEmbedding_faceExtendedTropMap`,
  `TauCeti.Toric.IsLatticeRational.range_faceExtendedTropMap`: open face localization maps.
- `TauCeti.Toric.tropConeStratum`, `TauCeti.Toric.tropDistinguishedPoint`,
  `TauCeti.Toric.faceKatoPoint`, `TauCeti.Toric.faceKatoOrderIso`,
  `TauCeti.Toric.existsUnique_mem_tropConeStratum`: prime monoid ideal correspondence and affine
  stratum partition.
- `TauCeti.Toric.tropConeStratumOrbitMap`, `TauCeti.Toric.nontrivial_tropConeStratum_bot`,
  `TauCeti.Toric.tropConeStratumHomeomorph`, `TauCeti.Toric.closure_tropConeStratum`,
  `TauCeti.Toric.tropConeStratum_subset_closure_iff`, `TauCeti.Toric.botHomeomorphVector`,
  `TauCeti.Toric.IsToricCone.isOpenEmbedding_ofVector`,
  `TauCeti.Toric.IsToricCone.denseRange_ofVector`: affine orbit homeomorphisms, closure order, and
  dense torus embedding.
-/

@[expose] public section

open Filter Multiplicative Set Topology

namespace TauCeti.Toric

section RationalCone

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ τ υ : PointedCone ℝ V}

/-- Restriction map `ι_{τ, σ} : C(Trop(S_τ), Trop(S_σ))` along a face `τ.IsFaceOf σ`. -/
noncomputable def faceExtendedTropMap (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ) :
    C(AffineExtendedTrop (dualSemigroup hi τ), AffineExtendedTrop (dualSemigroup hi σ)) :=
  AffineExtendedTrop.comap (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le))

/-- Definitional unfolding of `faceExtendedTropMap`. -/
theorem faceExtendedTropMap_def (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ) :
    faceExtendedTropMap hi hτσ =
      AffineExtendedTrop.comap (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)) := rfl

/-- Evaluation of `faceExtendedTropMap hi hτσ y` at a dual semigroup element `m`. -/
@[simp, grind =] theorem faceExtendedTropMap_apply (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ)
    (y : AffineExtendedTrop (dualSemigroup hi τ)) (m : dualSemigroup hi σ) :
    faceExtendedTropMap hi hτσ y m = y ⟨m.1, dualSemigroup_anti hi hτσ.le m.2⟩ := rfl

/-- `faceExtendedTropMap` along the reflexive face inclusion `σ ≼ σ` is the identity map. -/
@[simp, grind =] theorem faceExtendedTropMap_id (hi : IsIntegralLattice i) :
    faceExtendedTropMap hi (PointedCone.IsFaceOf.refl σ) = ContinuousMap.id _ := by ext; rfl

/-- Functoriality of `faceExtendedTropMap` under composition of face inclusions. -/
@[simp, grind =] theorem faceExtendedTropMap_comp (hi : IsIntegralLattice i) (hυτ : υ.IsFaceOf τ)
    (hτσ : τ.IsFaceOf σ) :
    (faceExtendedTropMap hi hτσ).comp (faceExtendedTropMap hi hυτ) =
      faceExtendedTropMap hi (hυτ.trans hτσ) := by ext; rfl

/-- `faceExtendedTropMap` is equivariant for the additive tropical torus `V`-action. -/
@[simp, grind =] theorem faceExtendedTropMap_vadd (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ)
    (v : V) (y : AffineExtendedTrop (dualSemigroup hi τ)) :
    faceExtendedTropMap hi hτσ (v +ᵥ y) = v +ᵥ faceExtendedTropMap hi hτσ y :=
  AffineExtendedTrop.ext fun _ ↦ rfl

/-- `faceExtendedTropMap` commutes with the tropical torus inclusion `ofVector`. -/
@[simp, grind =] theorem faceExtendedTropMap_ofVector (hi : IsIntegralLattice i)
    (hτσ : τ.IsFaceOf σ) (v : V) :
    faceExtendedTropMap hi hτσ (ofVector hi τ v) = ofVector hi σ v :=
  AffineExtendedTrop.ext fun _ ↦ rfl

end RationalCone

section WithTopHelpers

private lemma nsmul_coe_withTop (a : ℕ) (r : ℝ) :
    a • (r : WithTop ℝ) = (((a : ℝ) * r : ℝ) : WithTop ℝ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

private lemma coe_untopD_zero {z : WithTop ℝ} (hz : z ≠ ⊤) :
    ((z.untopD 0 : ℝ) : WithTop ℝ) = z := by
  lift z to ℝ using hz; simp

end WithTopHelpers

section FaceLocalization

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ τ : PointedCone ℝ V}

private lemma mem_range_faceExtendedTropMap_of_ne_top (hi : IsIntegralLattice i)
    (hτσ : τ.IsFaceOf σ) (m₀ : dualSemigroup hi σ) (k : dualSemigroup hi τ → ℕ)
    (hk : ∀ u : dualSemigroup hi τ, (u : N →+ ℤ) + k u • m₀.1 ∈ dualSemigroup hi σ)
    {x : AffineExtendedTrop (dualSemigroup hi σ)} (hx : x m₀ ≠ ⊤) :
    x ∈ Set.range (faceExtendedTropMap hi hτσ) := by
  lift (x m₀) to ℝ using hx with r hr
  have hwd : ∀ (u : dualSemigroup hi τ) (n : ℕ)
      (hn : (u : N →+ ℤ) + n • m₀.1 ∈ dualSemigroup hi σ),
      x ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ + ((-(k u : ℝ) * r : ℝ) : WithTop ℝ) =
        x ⟨(u : N →+ ℤ) + n • m₀.1, hn⟩ + ((-(n : ℝ) * r : ℝ) : WithTop ℝ) := fun u n hn ↦ by
    have hcomm : (⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ : dualSemigroup hi σ) + n • m₀ =
        ⟨(u : N →+ ℤ) + n • m₀.1, hn⟩ + k u • m₀ := Subtype.ext <| by
      change ((u : N →+ ℤ) + k u • m₀.1) + n • m₀.1 = ((u : N →+ ℤ) + n • m₀.1) + k u • m₀.1
      abel
    have hxcomm := congrArg x hcomm
    rw [map_add, map_add, map_nsmul, map_nsmul, ← hr, nsmul_coe_withTop, nsmul_coe_withTop]
      at hxcomm
    have hadd := congrArg (· + ((-((k u : ℝ) + (n : ℝ)) * r : ℝ) : WithTop ℝ)) hxcomm
    simpa only [add_assoc, ← WithTop.coe_add,
      show (n : ℝ) * r + -((k u : ℝ) + (n : ℝ)) * r = -(k u : ℝ) * r by ring,
      show (k u : ℝ) * r + -((k u : ℝ) + (n : ℝ)) * r = -(n : ℝ) * r by ring] using hadd
  refine ⟨⟨{
    toFun := fun u ↦ x ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ + ((-(k u : ℝ) * r : ℝ) : WithTop ℝ)
    map_zero' := by
      rw [hwd 0 0 (by simp)]
      rw [show (⟨((0 : dualSemigroup hi τ) : N →+ ℤ) + 0 • m₀.1, by simp⟩ :
        dualSemigroup hi σ) = 0 from Subtype.ext (by simp), map_zero]; simp
    map_add' := fun u v ↦ by
      have huv : ((u + v : dualSemigroup hi τ) : N →+ ℤ) + (k u + k v) • m₀.1 ∈
          dualSemigroup hi σ := by
        have heq : ((u + v : dualSemigroup hi τ) : N →+ ℤ) + (k u + k v) • m₀.1 =
            ((u : N →+ ℤ) + k u • m₀.1) + ((v : N →+ ℤ) + k v • m₀.1) := by
          simp only [AddSubmonoid.coe_add, add_smul]; abel
        rw [heq]; exact (dualSemigroup hi σ).add_mem (hk u) (hk v)
      rw [hwd (u + v) (k u + k v) huv]
      have hsplit : (⟨((u + v : dualSemigroup hi τ) : N →+ ℤ) + (k u + k v) • m₀.1, huv⟩ :
          dualSemigroup hi σ) =
          ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ + ⟨(v : N →+ ℤ) + k v • m₀.1, hk v⟩ := by
        refine Subtype.ext ?_
        change (u : N →+ ℤ) + (v : N →+ ℤ) + (k u + k v) • m₀.1 =
          ((u : N →+ ℤ) + k u • m₀.1) + ((v : N →+ ℤ) + k v • m₀.1)
        rw [add_smul]; abel
      rw [hsplit, map_add,
        show (-((k u + k v : ℕ) : ℝ) * r : ℝ) = -(k u : ℝ) * r + -(k v : ℝ) * r by
          push_cast; ring,
        WithTop.coe_add]
      ac_rfl
  }⟩, AffineExtendedTrop.ext fun s ↦ ?_⟩
  let us : dualSemigroup hi τ := AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le) s
  change x ⟨(us : N →+ ℤ) + k us • m₀.1, hk us⟩ + ((-(k us : ℝ) * r : ℝ) : WithTop ℝ) = x s
  rw [hwd us 0 (by simp [us, s.2]), show (⟨(us : N →+ ℤ) + 0 • m₀.1, by simp [us, s.2]⟩ :
    dualSemigroup hi σ) = s from Subtype.ext (by simp [us])]; simp

/-- When `τ = σ ⊓ ker m₀` for `m₀ ∈ S_σ` on a finitely generated cone `σ`, `faceExtendedTropMap` is
an open topological embedding with range `{x | x m₀ ≠ ⊤}`. -/
theorem isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq (hi : IsIntegralLattice i)
    (hσ : σ.FG) (hτσ : τ.IsFaceOf σ) (m₀ : dualSemigroup hi σ)
    (hm₀ : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀.1)) = τ) :
    IsOpenEmbedding (faceExtendedTropMap hi hτσ) ∧
      Set.range (faceExtendedTropMap hi hτσ) = {x | x m₀ ≠ ⊤} := by
  have hm₀_zero : ∀ v ∈ τ, hi.realCharacter m₀.1 v = 0 := by subst hm₀; exact fun _ hv ↦ hv.2
  have hneg : -(m₀ : N →+ ℤ) ∈ dualSemigroup hi τ :=
    (mem_dualSemigroup hi _).mpr fun v hv ↦ by simp [hm₀_zero v hv]
  have hne_top : ∀ y : AffineExtendedTrop (dualSemigroup hi τ),
      faceExtendedTropMap hi hτσ y m₀ ≠ ⊤ := fun y hy ↦ by
    have h0 : y ⟨m₀.1, dualSemigroup_anti hi hτσ.le m₀.2⟩ + y ⟨-(m₀ : N →+ ℤ), hneg⟩ = 0 := by
      rw [← map_add, show (⟨m₀.1, dualSemigroup_anti hi hτσ.le m₀.2⟩ : dualSemigroup hi τ) +
        ⟨-(m₀ : N →+ ℤ), hneg⟩ = 0 from Subtype.ext (add_neg_cancel _), map_zero]
    change y ⟨m₀.1, dualSemigroup_anti hi hτσ.le m₀.2⟩ = ⊤ at hy
    rw [hy, WithTop.top_add] at h0
    exact WithTop.top_ne_coe h0
  have hu_mem : ∀ u : dualSemigroup hi τ,
      (u : N →+ ℤ) ∈ dualSemigroup hi
        (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀.1))) := by
    rw [hm₀]; exact fun u ↦ u.2
  choose k hk using fun u : dualSemigroup hi τ ↦
    exists_add_nsmul_mem_dualSemigroup hi hσ m₀.2 (hu_mem u)
  have hrec : ∀ (y : AffineExtendedTrop (dualSemigroup hi τ)) (u : dualSemigroup hi τ),
      y u = faceExtendedTropMap hi hτσ y ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ +
        ((-(k u : ℝ) * (faceExtendedTropMap hi hτσ y m₀).untopD 0 : ℝ) : WithTop ℝ) := by
    intro y u
    lift (faceExtendedTropMap hi hτσ y m₀) to ℝ using hne_top y with r hr
    have heq : (⟨(u : N →+ ℤ) + k u • m₀.1, dualSemigroup_anti hi hτσ.le (hk u)⟩ :
        dualSemigroup hi τ) = u + k u • ⟨m₀.1, dualSemigroup_anti hi hτσ.le m₀.2⟩ :=
      Subtype.ext rfl
    change y u = y ⟨(u : N →+ ℤ) + k u • m₀.1, dualSemigroup_anti hi hτσ.le (hk u)⟩ +
      ((-(k u : ℝ) * ((r : WithTop ℝ).untopD 0) : ℝ) : WithTop ℝ)
    rw [heq, map_add, map_nsmul, show y ⟨m₀.1, dualSemigroup_anti hi hτσ.le m₀.2⟩ = r from hr.symm,
      WithTop.untopD_coe, nsmul_coe_withTop, add_assoc, ← WithTop.coe_add,
      show (k u : ℝ) * r + -(k u : ℝ) * r = 0 by ring, WithTop.coe_zero, add_zero]
  have hinj : Function.Injective (faceExtendedTropMap hi hτσ) := fun y₁ y₂ hy ↦
    AffineExtendedTrop.ext fun u ↦ by rw [hrec y₁ u, hrec y₂ u, hy]
  have hrange : Set.range (faceExtendedTropMap hi hτσ) = {x | x m₀ ≠ ⊤} :=
    Set.Subset.antisymm (fun _ ⟨y, hy⟩ ↦ hy ▸ hne_top y) fun _ hx ↦
      mem_range_faceExtendedTropMap_of_ne_top hi hτσ m₀ k hk hx
  have hind : IsInducing (faceExtendedTropMap hi hτσ) := by
    refine ⟨le_antisymm (faceExtendedTropMap hi hτσ).continuous.le_induced ?_⟩
    change _ ≤ TopologicalSpace.induced
      (fun y : AffineExtendedTrop (dualSemigroup hi τ) ↦ (⇑y : dualSemigroup hi τ → WithTop ℝ))
      Pi.topologicalSpace
    rw [induced_to_pi]
    refine le_iInf fun u ↦ ?_
    rw [funext fun y ↦ hrec y u]
    have hcont_on : ContinuousOn
        (fun x : AffineExtendedTrop (dualSemigroup hi σ) ↦
          x ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ +
            ((-(k u : ℝ) * (x m₀).untopD 0 : ℝ) : WithTop ℝ))
        {x | x m₀ ≠ ⊤} :=
      (AffineExtendedTrop.continuous_eval _).continuousOn.add
        (WithTop.continuous_coe.comp_continuousOn
          (continuousOn_const.mul
            ((WithTop.continuousOn_untopD 0).comp
              (AffineExtendedTrop.continuous_eval m₀).continuousOn fun _ hx ↦ hx)))
    have hfactor : (fun y : AffineExtendedTrop (dualSemigroup hi τ) ↦
        faceExtendedTropMap hi hτσ y ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ +
          ((-(k u : ℝ) * (faceExtendedTropMap hi hτσ y m₀).untopD 0 : ℝ) : WithTop ℝ)) =
        (fun x : {x : AffineExtendedTrop (dualSemigroup hi σ) | x m₀ ≠ ⊤} ↦
          x.1 ⟨(u : N →+ ℤ) + k u • m₀.1, hk u⟩ +
            ((-(k u : ℝ) * (x.1 m₀).untopD 0 : ℝ) : WithTop ℝ)) ∘
          fun y ↦ ⟨faceExtendedTropMap hi hτσ y, hne_top y⟩ := rfl
    rw [hfactor, ← induced_compose]
    have hind_sub : TopologicalSpace.induced
        (fun y : AffineExtendedTrop (dualSemigroup hi τ) ↦
          (⟨faceExtendedTropMap hi hτσ y, hne_top y⟩ :
            {x : AffineExtendedTrop (dualSemigroup hi σ) | x m₀ ≠ ⊤}))
        instTopologicalSpaceSubtype =
        TopologicalSpace.induced (faceExtendedTropMap hi hτσ) inferInstance := by
      rw [instTopologicalSpaceSubtype, induced_compose]; rfl
    rw [← hind_sub]
    exact induced_mono (continuousOn_iff_continuous_domRestrict.mp hcont_on).le_induced
  exact ⟨⟨⟨hind, hinj⟩, hrange ▸ isOpen_ne_fun (AffineExtendedTrop.continuous_eval m₀)
    continuous_const⟩, hrange⟩

/-- For every face `τ.IsFaceOf σ` of a lattice-rational cone `σ`, `faceExtendedTropMap` is an open
topological embedding. -/
theorem IsLatticeRational.isOpenEmbedding_faceExtendedTropMap (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    IsOpenEmbedding (faceExtendedTropMap hi hτσ) := by
  obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
  exact (isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq hi hσ.fg hτσ ⟨m₀, hm₀⟩ hcut).1

/-- Intrinsic range of `faceExtendedTropMap` for a face `τ.IsFaceOf σ` of a lattice-rational cone:
`{x | ∀ m ∈ S_σ, (∀ v ∈ τ, m_ℝ(v) = 0) → x m ≠ ⊤}`. -/
theorem IsLatticeRational.range_faceExtendedTropMap (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    Set.range (faceExtendedTropMap hi hτσ) =
      {x | ∀ m : dualSemigroup hi σ, (∀ v ∈ τ, hi.realCharacter m.1 v = 0) → x m ≠ ⊤} := by
  obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩ m hm
    have hcut_m : (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m.1))).IsFaceOf σ :=
      PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup hi m.1).mp m.2)
    have hle : τ ≤ σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m.1)) :=
      le_inf hτσ.le fun v hv ↦ hm v hv
    have htf : τ.IsFaceOf (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m.1))) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le hτσ hcut_m).mpr hle
    have hmem : faceExtendedTropMap hi hτσ y ∈ Set.range (faceExtendedTropMap hi hcut_m) :=
      ⟨faceExtendedTropMap hi htf y, by rw [← ContinuousMap.comp_apply, faceExtendedTropMap_comp]⟩
    rwa [(isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq hi hσ.fg hcut_m m rfl).2] at hmem
  · rw [(isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq hi hσ.fg hτσ ⟨m₀, hm₀⟩ hcut).2]
    exact hx ⟨m₀, hm₀⟩ fun v hv ↦ (hcut ▸ hv).2

end FaceLocalization

section ConeStrata

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

private lemma realCharacter_eq_zero_of_inf_ker_eq (hi : IsIntegralLattice i) {F : σ.Face}
    {m₀ : N →+ ℤ} (hcut : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀)) = F)
    {y : V} (hy : y ∈ F) : hi.realCharacter m₀ y = 0 := by
  have hy' : y ∈ σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀)) := by
    rw [hcut]; exact hy
  exact hy'.2

/-- Tropical cone stratum `O^trop(F) ⊆ Trop(S_σ)` of a face `F : σ.Face`. -/
def tropConeStratum (hi : IsIntegralLattice i) (F : σ.Face) :
    Set (AffineExtendedTrop (dualSemigroup hi σ)) :=
  {x | ∀ m : dualSemigroup hi σ, x m ≠ ⊤ ↔ ∀ y ∈ F, hi.realCharacter m.1 y = 0}

/-- Definitional unfolding of `tropConeStratum`. -/
theorem tropConeStratum_def (hi : IsIntegralLattice i) (F : σ.Face) :
    tropConeStratum hi F =
      {x : AffineExtendedTrop (dualSemigroup hi σ) |
        ∀ m : dualSemigroup hi σ, x m ≠ ⊤ ↔ ∀ y ∈ F, hi.realCharacter m.1 y = 0} := rfl

/-- Membership characterization of the affine tropical cone stratum `tropConeStratum hi F`. -/
@[grind =] theorem mem_tropConeStratum (hi : IsIntegralLattice i) (F : σ.Face)
    {x : AffineExtendedTrop (dualSemigroup hi σ)} :
    x ∈ tropConeStratum hi F ↔
      ∀ m : dualSemigroup hi σ, x m ≠ ⊤ ↔ ∀ y ∈ F, hi.realCharacter m.1 y = 0 := Iff.rfl

/-- Distinguished basepoint `x_F ∈ O^trop(F)` sending `m ↦ 0` if `m_ℝ|_F = 0` and `⊤` otherwise. -/
noncomputable def tropDistinguishedPoint (hi : IsIntegralLattice i) (F : σ.Face) :
    AffineExtendedTrop (dualSemigroup hi σ) where
  toAddMonoidHom := by
    classical
    refine
      { toFun := fun m ↦ if ∀ y ∈ F, hi.realCharacter m.1 y = 0 then 0 else ⊤
        map_zero' := by simp
        map_add' := fun a b ↦ ?_ }
    have hiff : (∀ y ∈ F, hi.realCharacter (a + b).1 y = 0) ↔
        (∀ y ∈ F, hi.realCharacter a.1 y = 0) ∧ (∀ y ∈ F, hi.realCharacter b.1 y = 0) := by
      have hzero : ∀ {y} (hy : y ∈ F), hi.realCharacter (a + b).1 y = 0 →
          hi.realCharacter a.1 y = 0 ∧ hi.realCharacter b.1 y = 0 := fun {y} hy hsum ↦ by
        change hi.realCharacter (a.1 + b.1) y = 0 at hsum
        rw [map_add, LinearMap.add_apply] at hsum
        exact (add_eq_zero_iff_of_nonneg ((mem_dualSemigroup hi a.1).mp a.2 (F.isFaceOf.le hy))
          ((mem_dualSemigroup hi b.1).mp b.2 (F.isFaceOf.le hy))).mp hsum
      refine ⟨fun hab ↦ ⟨fun y hy ↦ (hzero hy (hab y hy)).1, fun y hy ↦ (hzero hy (hab y hy)).2⟩,
        fun ⟨ha, hb⟩ y hy ↦ ?_⟩
      change hi.realCharacter (a.1 + b.1) y = 0
      rw [map_add, LinearMap.add_apply, ha y hy, hb y hy, add_zero]
    by_cases ha : ∀ y ∈ F, hi.realCharacter a.1 y = 0 <;>
      by_cases hb : ∀ y ∈ F, hi.realCharacter b.1 y = 0
    · rw [ite_eq_left (hiff.mpr ⟨ha, hb⟩), ite_eq_left ha, ite_eq_left hb, add_zero]
    · rw [ite_eq_right (fun h ↦ hb (hiff.mp h).2), ite_eq_left ha, ite_eq_right hb, WithTop.add_top]
    · rw [ite_eq_right (fun h ↦ ha (hiff.mp h).1), ite_eq_right ha, ite_eq_left hb, WithTop.top_add]
    · rw [ite_eq_right (fun h ↦ ha (hiff.mp h).1), ite_eq_right ha, ite_eq_right hb,
        WithTop.top_add]

/-- `tropDistinguishedPoint hi F` vanishes on `m` whenever `m_ℝ|_F = 0`. -/
@[simp] theorem tropDistinguishedPoint_apply_of_eq_zero (hi : IsIntegralLattice i) (F : σ.Face)
    {m : dualSemigroup hi σ} (hm : ∀ y ∈ F, hi.realCharacter m.1 y = 0) :
    tropDistinguishedPoint hi F m = 0 := by
  classical
  change (if ∀ y ∈ F, hi.realCharacter m.1 y = 0 then (0 : WithTop ℝ) else ⊤) = 0
  exact ite_eq_left hm

/-- `tropDistinguishedPoint hi F` equals `⊤` on `m` whenever `m_ℝ|_F ≠ 0`. -/
@[simp] theorem tropDistinguishedPoint_apply_of_ne_zero (hi : IsIntegralLattice i) (F : σ.Face)
    {m : dualSemigroup hi σ} (hm : ¬ ∀ y ∈ F, hi.realCharacter m.1 y = 0) :
    tropDistinguishedPoint hi F m = ⊤ := by
  classical
  change (if ∀ y ∈ F, hi.realCharacter m.1 y = 0 then (0 : WithTop ℝ) else ⊤) = ⊤
  exact ite_eq_right hm

/-- The distinguished point `tropDistinguishedPoint hi F` lies in `tropConeStratum hi F`. -/
theorem tropDistinguishedPoint_mem_tropConeStratum (hi : IsIntegralLattice i) (F : σ.Face) :
    tropDistinguishedPoint hi F ∈ tropConeStratum hi F := fun m ↦ by
  by_cases hm : ∀ y ∈ F, hi.realCharacter m.1 y = 0
  · rw [tropDistinguishedPoint_apply_of_eq_zero hi F hm]
    exact ⟨fun _ ↦ hm, fun _ ↦ WithTop.zero_ne_top⟩
  · rw [tropDistinguishedPoint_apply_of_ne_zero hi F hm]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hm⟩

/-- Every affine tropical cone stratum `tropConeStratum hi F` is nonempty. -/
theorem nonempty_tropConeStratum (hi : IsIntegralLattice i) (F : σ.Face) :
    (tropConeStratum hi F).Nonempty :=
  ⟨tropDistinguishedPoint hi F, tropDistinguishedPoint_mem_tropConeStratum hi F⟩

/-- The `V`-action on `Trop(S_σ)` preserves each affine tropical cone stratum
`tropConeStratum hi F`. -/
@[grind =] theorem vadd_mem_tropConeStratum_iff (hi : IsIntegralLattice i) (F : σ.Face)
    (v : V) {x : AffineExtendedTrop (dualSemigroup hi σ)} :
    v +ᵥ x ∈ tropConeStratum hi F ↔ x ∈ tropConeStratum hi F := by
  refine forall_congr' fun m ↦ iff_congr ?_ Iff.rfl
  rw [vadd_apply, ne_eq, WithTop.add_eq_top]
  simp [WithTop.coe_ne_top]

/-- Prime monoid ideal `{m ∈ S_σ | ¬ m_ℝ|_F = 0}` associated to a face `F : σ.Face`. -/
noncomputable def faceKatoPoint (hi : IsIntegralLattice i) (F : σ.Face) :
    KatoSpectrum (Multiplicative (dualSemigroup hi σ)) :=
  AffineExtendedTrop.katoSupport (tropDistinguishedPoint hi F)

/-- Membership in `faceKatoPoint hi F` characterizes dual semigroup elements nonzero on `F`. -/
@[grind =] theorem mem_faceKatoPoint_iff (hi : IsIntegralLattice i) (F : σ.Face)
    (m : Multiplicative (dualSemigroup hi σ)) :
    m ∈ faceKatoPoint hi F ↔ ¬ ∀ y ∈ F, hi.realCharacter m.toAdd.1 y = 0 := by
  change tropDistinguishedPoint hi F m.toAdd = ⊤ ↔ _
  by_cases hm : ∀ y ∈ F, hi.realCharacter m.toAdd.1 y = 0
  · rw [tropDistinguishedPoint_apply_of_eq_zero hi F hm]
    exact ⟨fun h ↦ absurd h WithTop.zero_ne_top, fun h ↦ absurd hm h⟩
  · rw [tropDistinguishedPoint_apply_of_ne_zero hi F hm]
    exact ⟨fun _ ↦ hm, fun _ ↦ rfl⟩

private lemma notMem_katoPoint_of_realCharacter_eq_zero (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (𝔭 : KatoSpectrum (Multiplicative (dualSemigroup hi σ)))
    (m : Multiplicative (dualSemigroup hi σ))
    (hm : ∀ y ∈ {v ∈ σ | ∀ m' : dualSemigroup hi σ, ofAdd m' ∉ 𝔭 → hi.realCharacter m'.1 v = 0},
      hi.realCharacter m.toAdd.1 y = 0) :
    m ∉ 𝔭 := by
  classical
  set Fset : Set V :=
    {v ∈ σ | ∀ m' : dualSemigroup hi σ, ofAdd m' ∉ 𝔭 → hi.realCharacter m'.1 v = 0}
  obtain ⟨s, hs⟩ := isLatticeRational_iff.mp hσ
  let J := s.filter fun n ↦ i n ∉ Fset
  by_cases hJ : J = ∅
  · have hF_eq : Fset = σ := Set.Subset.antisymm (fun _ h ↦ h.1) (by
      intro v hv
      rw [hs] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨n, hn, rfl⟩
        by_contra hnot
        have : n ∈ J := Finset.mem_filter.mpr ⟨hn, hnot⟩
        simp [hJ] at this
      | zero => exact ⟨zero_mem σ, fun _ _ ↦ map_zero _⟩
      | add x y _ _ ihx ihy =>
        exact ⟨σ.add_mem ihx.1 ihy.1,
          fun m' hm' ↦ by rw [map_add, ihx.2 m' hm', ihy.2 m' hm', add_zero]⟩
      | smul c x _ ihx =>
        exact ⟨σ.smul_mem c.2 ihx.1,
          fun m' hm' ↦ by rw [← Nonneg.coe_smul, map_smul, ihx.2 m' hm', smul_zero]⟩)
    have hneg : -(m.toAdd.1) ∈ dualSemigroup hi σ :=
      (mem_dualSemigroup hi _).mpr fun v hv ↦ by simp [hm v (hF_eq ▸ hv)]
    have hunit : IsUnit m :=
      ⟨⟨m, ofAdd ⟨-(m.toAdd.1), hneg⟩, by ext; simp, by ext; simp⟩, rfl⟩
    exact 𝔭.notMem_of_isUnit hunit
  · have hex : ∀ n ∈ J, ∃ m' : dualSemigroup hi σ, ofAdd m' ∉ 𝔭 ∧ 1 ≤ m'.1 n := fun n hn ↦ by
      have hn_in : i n ∈ σ := hs ▸ PointedCone.subset_hull ⟨n, (Finset.mem_filter.mp hn).1, rfl⟩
      have hn_not : i n ∉ Fset := (Finset.mem_filter.mp hn).2
      obtain ⟨m', hm'_not, hne⟩ :
          ∃ m' : dualSemigroup hi σ, ofAdd m' ∉ 𝔭 ∧ hi.realCharacter m'.1 (i n) ≠ 0 := by
        by_contra! hall; exact hn_not ⟨hn_in, hall⟩
      have hlt := lt_of_le_of_ne ((mem_dualSemigroup hi m'.1).mp m'.2 hn_in) hne.symm
      rw [hi.realCharacter_apply, Int.cast_pos] at hlt
      exact ⟨m', hm'_not, hlt⟩
    choose μ hμ_not hμ_ge using hex
    let m_star : dualSemigroup hi σ := ∑ n : J, μ n.1 n.2
    have hm_star_not : ofAdd m_star ∉ 𝔭 := by
      have hface : ∏ n : J, ofAdd (μ n.1 n.2) ∈ 𝔭.faceSubmonoid :=
        𝔭.faceSubmonoid.prod_mem fun n _ ↦ hμ_not n.1 n.2
      rwa [← ofAdd_sum] at hface
    have hpos_J : ∀ n ∈ J, 1 ≤ m_star.1 n := fun n hn ↦ by
      have hnonneg : ∀ a : J, 0 ≤ (μ a.1 a.2).1 n := fun a ↦ by
        have hmem : i n ∈ σ := hs ▸ PointedCone.subset_hull ⟨n, (Finset.mem_filter.mp hn).1, rfl⟩
        have hr := (mem_dualSemigroup hi (μ a.1 a.2).1).mp (μ a.1 a.2).2 hmem
        rw [hi.realCharacter_apply] at hr
        exact_mod_cast hr
      have hsum_val : m_star.1 n = ∑ a : J, (μ a.1 a.2).1 n := by
        have hcoe : (m_star : N →+ ℤ) = ∑ a : J, (μ a.1 a.2).1 :=
          map_sum (dualSemigroup hi σ).subtype _ _
        rw [show m_star.1 n = (AddMonoidHom.eval n : (N →+ ℤ) →+ ℤ) (m_star : N →+ ℤ) from rfl,
          hcoe, map_sum]; rfl
      rw [hsum_val]
      exact (hμ_ge n hn).trans
        (Finset.single_le_sum (fun a _ ↦ hnonneg a) (Finset.mem_univ ⟨n, hn⟩))
    let r : ℕ := 1 + J.sup fun n ↦ (m.toAdd.1 n).toNat
    have hm'_mem : r • m_star.1 - m.toAdd.1 ∈ dualSemigroup hi σ := by
      have hmem_hull : r • m_star.1 - m.toAdd.1 ∈
          dualSemigroup hi (PointedCone.hull ℝ (i '' (s : Set N))) := by
        rw [mem_dualSemigroup_hull_image]
        intro n hn
        by_cases hnJ : n ∈ J
        · have h2 : (m.toAdd.1 n).toNat ≤ J.sup fun a ↦ (m.toAdd.1 a).toNat :=
            Finset.le_sup (f := fun a ↦ (m.toAdd.1 a).toNat) hnJ
          have hrm : (r : ℤ) ≤ (r : ℤ) * m_star.1 n :=
            le_mul_of_one_le_right (Nat.cast_nonneg r) (hpos_J n hnJ)
          have hr_ge : m.toAdd.1 n ≤ (r : ℤ) :=
            (Int.self_le_toNat _).trans
              (Int.ofNat_le.mpr ((Nat.le_add_left _ 1).trans (Nat.add_le_add_left h2 1)))
          change 0 ≤ (r : ℤ) * m_star.1 n - m.toAdd.1 n; omega
        · have hnF : i n ∈ Fset := by
            by_contra hnot; exact hnJ (Finset.mem_filter.mpr ⟨hn, hnot⟩)
          have hm0 : m.toAdd.1 n = 0 := by
            have := hm (i n) hnF; rwa [hi.realCharacter_apply, Int.cast_eq_zero] at this
          have hms0 : m_star.1 n = 0 := by
            have := hnF.2 m_star hm_star_not
            rwa [hi.realCharacter_apply, Int.cast_eq_zero] at this
          change 0 ≤ (r : ℤ) * m_star.1 n - m.toAdd.1 n; simp [hm0, hms0]
      rwa [← hs] at hmem_hull
    let m' : dualSemigroup hi σ := ⟨r • m_star.1 - m.toAdd.1, hm'_mem⟩
    have hsum_eq : m * ofAdd m' = (ofAdd m_star) ^ r := by
      rw [← ofAdd_toAdd m, ← ofAdd_add, ← ofAdd_nsmul]
      congr 1; apply Subtype.ext; ext p
      change m.toAdd.1 p + ((r : ℤ) * m_star.1 p - m.toAdd.1 p) = (r : ℤ) * m_star.1 p
      ring
    exact fun hm_in ↦ (𝔭.faceSubmonoid.pow_mem hm_star_not r)
      (hsum_eq ▸ 𝔭.mul_mem_right hm_in (ofAdd m'))

/-- Order-preserving bijection `σ.Face ≃o KatoSpectrum (Multiplicative (dualSemigroup hi σ))`
between faces of a lattice-rational cone `σ` and prime monoid ideals of `S_σ`. -/
noncomputable def faceKatoOrderIso (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) :
    σ.Face ≃o KatoSpectrum (Multiplicative (dualSemigroup hi σ)) where
  toFun := faceKatoPoint hi
  invFun 𝔭 :=
    ⟨{ toAddSubmonoid :=
        { carrier := {v ∈ σ | ∀ m : dualSemigroup hi σ, ofAdd m ∉ 𝔭 → hi.realCharacter m.1 v = 0}
          zero_mem' := ⟨zero_mem σ, fun _ _ ↦ map_zero _⟩
          add_mem' := fun ha hb ↦ ⟨σ.add_mem ha.1 hb.1,
            fun m hm ↦ by rw [map_add, ha.2 m hm, hb.2 m hm, add_zero]⟩ }
       smul_mem' := fun c _ hx ↦ ⟨σ.smul_mem c.2 hx.1,
        fun m hm ↦ by rw [← Nonneg.coe_smul, map_smul, hx.2 m hm, smul_zero]⟩ },
     ⟨fun _ hx ↦ hx.1, fun {x y a} hx hy ha hxy ↦ ⟨hx, fun m hm ↦ by
        have hsum := hxy.2 m hm
        rw [map_add, map_smul, smul_eq_mul] at hsum
        have hax := (add_eq_zero_iff_of_nonneg
          (mul_nonneg ha.le ((mem_dualSemigroup hi m.1).mp m.2 hx))
          ((mem_dualSemigroup hi m.1).mp m.2 hy)).mp hsum |>.1
        exact (mul_eq_zero.mp hax).resolve_left ha.ne'⟩⟩⟩
  left_inv F := by
    obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi F.isFaceOf
    refine PointedCone.Face.ext fun v ↦ ⟨fun ⟨hvσ, hv⟩ ↦ ?_, fun hvF ↦ ⟨F.isFaceOf.le hvF, ?_⟩⟩
    · have hm₀_not : ofAdd (⟨m₀, hm₀⟩ : dualSemigroup hi σ) ∉ faceKatoPoint hi F := by
        rw [mem_faceKatoPoint_iff, not_not]
        exact fun _ hy ↦ realCharacter_eq_zero_of_inf_ker_eq hi hcut hy
      have hmem : v ∈ σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀)) :=
        ⟨hvσ, hv ⟨m₀, hm₀⟩ hm₀_not⟩
      rw [hcut] at hmem; exact hmem
    · intro m hm
      rw [mem_faceKatoPoint_iff, not_not] at hm
      exact hm v hvF
  right_inv 𝔭 := by
    ext m
    rw [mem_faceKatoPoint_iff]
    change (¬ ∀ y ∈ {v ∈ σ | ∀ m' : dualSemigroup hi σ, ofAdd m' ∉ 𝔭 → hi.realCharacter m'.1 v = 0},
        hi.realCharacter m.toAdd.1 y = 0) ↔ m ∈ 𝔭
    rw [← not_iff_not, not_not]
    exact ⟨notMem_katoPoint_of_realCharacter_eq_zero hi hσ 𝔭 m, fun hm y hy ↦ hy.2 m.toAdd hm⟩
  map_rel_iff' {F G} := by
    refine ⟨fun h v hvF ↦ ?_, fun h m hm ↦ ?_⟩
    · obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi G.isFaceOf
      have hv0 : hi.realCharacter m₀ v = 0 := by
        by_contra hne
        have hmem_F : ofAdd (⟨m₀, hm₀⟩ : dualSemigroup hi σ) ∈ faceKatoPoint hi F := by
          rw [mem_faceKatoPoint_iff]; exact fun hall ↦ hne (hall v hvF)
        have hmem_G : ofAdd (⟨m₀, hm₀⟩ : dualSemigroup hi σ) ∈ faceKatoPoint hi G := h hmem_F
        rw [mem_faceKatoPoint_iff] at hmem_G
        exact hmem_G fun _ hy ↦ realCharacter_eq_zero_of_inf_ker_eq hi hcut hy
      have hmem : v ∈ σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀)) :=
        ⟨F.isFaceOf.le hvF, hv0⟩
      rw [hcut] at hmem; exact hmem
    · change m ∈ faceKatoPoint hi F at hm
      change m ∈ faceKatoPoint hi G
      rw [mem_faceKatoPoint_iff] at hm ⊢
      exact fun hG ↦ hm fun y hy ↦ hG y (h hy)

/-- An affine tropical point lies in `tropConeStratum hi F` iff its Kato support equals
`faceKatoPoint hi F`. -/
theorem mem_tropConeStratum_iff_katoSupport (hi : IsIntegralLattice i) (F : σ.Face)
    (x : AffineExtendedTrop (dualSemigroup hi σ)) :
    x ∈ tropConeStratum hi F ↔ AffineExtendedTrop.katoSupport x = faceKatoPoint hi F := by
  rw [KatoSpectrum.ext_iff]
  refine ⟨fun hx m ↦ ?_, fun hx m ↦ ?_⟩
  · rw [AffineExtendedTrop.mem_katoSupport_iff, mem_faceKatoPoint_iff, ← not_iff_not, not_not]
    exact hx m.toAdd
  · have hm := hx (ofAdd m)
    rw [AffineExtendedTrop.mem_katoSupport_iff, mem_faceKatoPoint_iff] at hm
    simpa [not_iff_not] using hm.not

/-- The affine strata `{tropConeStratum hi F}_{F : σ.Face}` partition `Trop(S_σ)`. -/
theorem existsUnique_mem_tropConeStratum (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ)
    (x : AffineExtendedTrop (dualSemigroup hi σ)) :
    ∃! F : σ.Face, x ∈ tropConeStratum hi F := by
  refine ⟨(faceKatoOrderIso hi hσ).symm (AffineExtendedTrop.katoSupport x), ?_, fun F hF ↦ ?_⟩
  · exact (mem_tropConeStratum_iff_katoSupport hi _ x).mpr
      ((faceKatoOrderIso hi hσ).apply_symm_apply _).symm
  · refine (faceKatoOrderIso hi hσ).injective ?_
    change faceKatoPoint hi F =
      faceKatoOrderIso hi hσ ((faceKatoOrderIso hi hσ).symm (AffineExtendedTrop.katoSupport x))
    rw [(faceKatoOrderIso hi hσ).apply_symm_apply]
    exact ((mem_tropConeStratum_iff_katoSupport hi F x).mp hF).symm

/-- Pairwise disjointness of distinct affine tropical cone strata. -/
theorem disjoint_tropConeStratum (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ)
    {F G : σ.Face} (hFG : F ≠ G) :
    Disjoint (tropConeStratum hi F) (tropConeStratum hi G) :=
  Set.disjoint_left.mpr fun x hxF hxG ↦
    hFG ((existsUnique_mem_tropConeStratum hi hσ x).unique hxF hxG)

/-- Partition identity `⋃ F : σ.Face, tropConeStratum hi F = Set.univ`. -/
theorem iUnion_tropConeStratum (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) :
    (⋃ F : σ.Face, tropConeStratum hi F) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨_, (existsUnique_mem_tropConeStratum hi hσ x).exists.choose_spec⟩

/-- Face localization preserves and reflects affine tropical cone strata. -/
theorem faceExtendedTropMap_mem_tropConeStratum_iff (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) {τ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ)
    (F : τ.Face) (y : AffineExtendedTrop (dualSemigroup hi τ)) :
    faceExtendedTropMap hi hτσ y ∈ tropConeStratum hi ⟨F.toPointedCone, F.isFaceOf.trans hτσ⟩ ↔
      y ∈ tropConeStratum hi F := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
    have hm_mem : m.1 ∈ dualSemigroup hi
        (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀))) := by
      rw [hcut]; exact m.2
    obtain ⟨k, hk⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm₀ hm_mem
    have hm₀_zero : ∀ w ∈ F, hi.realCharacter m₀ w = 0 := fun w hw ↦
      (hcut ▸ F.isFaceOf.le hw : w ∈ σ ⊓ _).2
    have hkm₀ : faceExtendedTropMap hi hτσ y ⟨m₀, hm₀⟩ ≠ ⊤ :=
      (h ⟨m₀, hm₀⟩).mpr hm₀_zero
    have hsum : y m + k • y ⟨m₀, dualSemigroup_anti hi hτσ.le hm₀⟩ =
        faceExtendedTropMap hi hτσ y ⟨m.1 + k • m₀, hk⟩ := by
      rw [← map_nsmul, ← map_add]; rfl
    have hk_ne : k • y ⟨m₀, dualSemigroup_anti hi hτσ.le hm₀⟩ ≠ ⊤ := fun htop ↦ by
      lift (faceExtendedTropMap hi hτσ y ⟨m₀, hm₀⟩) to ℝ using hkm₀ with r hr
      rw [show y ⟨m₀, dualSemigroup_anti hi hτσ.le hm₀⟩ = r from hr.symm, nsmul_coe_withTop] at htop
      exact WithTop.coe_ne_top htop
    have hne_iff : y m ≠ ⊤ ↔ y m + k • y ⟨m₀, dualSemigroup_anti hi hτσ.le hm₀⟩ ≠ ⊤ := by
      rw [WithTop.add_ne_top]; exact (and_iff_left hk_ne).symm
    rw [hne_iff, hsum, h ⟨m.1 + k • m₀, hk⟩]
    refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ?_
    change hi.realCharacter (m.1 + k • m₀) w = 0 ↔ hi.realCharacter m.1 w = 0
    rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, hm₀_zero w hw, smul_zero,
      add_zero]
  · rw [faceExtendedTropMap_apply]
    exact h ⟨m.1, dualSemigroup_anti hi hτσ.le m.2⟩

/-- `faceExtendedTropMap hi hτσ` maps the distinguished basepoint of `F` on `τ` to that of
`F` viewed as a face of `σ`. -/
@[simp] theorem faceExtendedTropMap_tropDistinguishedPoint (hi : IsIntegralLattice i)
    {τ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) (F : τ.Face) :
    faceExtendedTropMap hi hτσ (tropDistinguishedPoint hi F) =
      tropDistinguishedPoint hi ⟨F.toPointedCone, F.isFaceOf.trans hτσ⟩ :=
  AffineExtendedTrop.ext fun m ↦ by
    by_cases hm : ∀ y ∈ F, hi.realCharacter m.1 y = 0
    · rw [faceExtendedTropMap_apply, tropDistinguishedPoint_apply_of_eq_zero hi F hm,
        tropDistinguishedPoint_apply_of_eq_zero hi _ hm]
    · rw [faceExtendedTropMap_apply, tropDistinguishedPoint_apply_of_ne_zero hi F hm,
        tropDistinguishedPoint_apply_of_ne_zero hi _ hm]

end ConeStrata

section ConeSpan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma span_cone_eq_ker_perp (hi : IsIntegralLattice i) {F : PointedCone ℝ V}
    (hF : IsLatticeRational i F) (v : V) :
    v ∈ Submodule.span ℝ (F : Set V) ↔
      ∀ m : N →+ ℤ, coneSublattice i F ≤ m.ker → hi.realCharacter m v = 0 := by
  refine ⟨fun hv m hm ↦ ?_, fun hv ↦ ?_⟩
  · have hzero : (F : Set V) ⊆ LinearMap.ker (hi.realCharacter m) :=
      (hF.forall_realCharacter_eq_zero_iff_coneSublattice_le_ker hi m).mpr hm
    exact Submodule.span_le.mpr hzero hv
  · classical
    let _ := hi.free; let _ := hi.finite
    let Q := N ⧸ coneSublattice i F
    have : Module.Finite ℤ Q :=
      Module.Finite.of_surjective (QuotientAddGroup.mk' (coneSublattice i F)).toIntLinearMap
        (QuotientAddGroup.mk'_surjective _)
    let π : N →ₗ[ℤ] Q := (QuotientAddGroup.mk' (coneSublattice i F)).toIntLinearMap
    obtain ⟨sec, hsec⟩ :=
      Module.projective_lifting_property π LinearMap.id (QuotientAddGroup.mk'_surjective _)
    let b := Module.Free.chooseBasis ℤ Q
    have : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := inferInstance
    have hdecomp : ∀ w : V, ∃ w₀ ∈ Submodule.span ℝ (F : Set V),
        ∃ r : Module.Free.ChooseBasisIndex ℤ Q → ℝ, w = w₀ + ∑ j, r j • i (sec (b j)) := by
      intro w
      have hw : w ∈ Submodule.span ℝ (Set.range i) := by rw [hi.span_range_eq_top]; trivial
      induction hw using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨n, rfl⟩
        have hker : n - sec (π n) ∈ coneSublattice i F := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change π (n - sec (π n)) = 0
          rw [map_sub, ← LinearMap.comp_apply, hsec, LinearMap.id_apply, sub_self]
        refine ⟨i (n - sec (π n)), mem_coneSublattice.mp hker, fun j ↦ (b.repr (π n) j : ℝ), ?_⟩
        have hbn : sec (π n) = ∑ j, b.repr (π n) j • sec (b j) := by
          conv_lhs => rw [← b.sum_repr (π n), map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ map_zsmul sec _ _
        have hin : i (sec (π n)) = ∑ j, (b.repr (π n) j : ℝ) • i (sec (b j)) := by
          rw [hbn, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, Int.cast_smul_eq_zsmul]
        rw [map_sub, ← hin, sub_add_cancel]
      | zero => exact ⟨0, zero_mem _, 0, by simp⟩
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨x₀, hx₀, rx, rfl⟩; rcases ihy with ⟨y₀, hy₀, ry, rfl⟩
        refine ⟨x₀ + y₀, add_mem hx₀ hy₀, rx + ry, ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      | smul c x _ ihx =>
        rcases ihx with ⟨x₀, hx₀, rx, rfl⟩
        refine ⟨c • x₀, Submodule.smul_mem _ c hx₀, c • rx, ?_⟩
        simp only [Pi.smul_apply, smul_add, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_smul]
    obtain ⟨w₀, hw₀, r, hr⟩ := hdecomp v
    have hr0 : ∀ j, r j = 0 := fun j ↦ by
      let mj : N →+ ℤ := (b.coord j).toAddMonoidHom.comp (QuotientAddGroup.mk' (coneSublattice i F))
      have hmj_ker : coneSublattice i F ≤ mj.ker := fun n hn ↦ by
        change (b.coord j) (QuotientAddGroup.mk' (coneSublattice i F) n) = 0
        have hn0 : QuotientAddGroup.mk' (coneSublattice i F) n = 0 :=
          (QuotientAddGroup.eq_zero_iff n).mpr hn
        rw [hn0, map_zero]
      have hvj := hv mj hmj_ker
      have hw₀j : hi.realCharacter mj w₀ = 0 := by
        have hz : (F : Set V) ⊆ LinearMap.ker (hi.realCharacter mj) :=
          (hF.forall_realCharacter_eq_zero_iff_coneSublattice_le_ker hi mj).mpr hmj_ker
        exact Submodule.span_le.mpr hz hw₀
      rw [hr, map_add, hw₀j, zero_add, map_sum] at hvj
      have hterm : ∀ k, hi.realCharacter mj (r k • i (sec (b k))) =
          if k = j then r k else 0 := fun k ↦ by
        rw [map_smul, hi.realCharacter_apply, smul_eq_mul]
        have hπs : π (sec (b k)) = b k := LinearMap.congr_fun hsec (b k)
        have hmk : mj (sec (b k)) = if k = j then 1 else 0 := by
          change b.coord j (π (sec (b k))) = _
          rw [hπs, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
        rw [hmk]; split_ifs with hkj <;> simp [hkj]
      simpa [hterm] using hvj
    rw [hr]; simpa [hr0] using hw₀

end ConeSpan

section OrbitMap

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Two translations `u +ᵥ x_F` and `v +ᵥ x_F` coincide iff `u - v ∈ span ℝ F`. -/
theorem vadd_tropDistinguishedPoint_eq_iff (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face) (u v : V) :
    u +ᵥ tropDistinguishedPoint hi F = v +ᵥ tropDistinguishedPoint hi F ↔
      u - v ∈ Submodule.span ℝ (F : Set V) := by
  have hcoe : (F : Set V) = (F.toPointedCone : Set V) := rfl
  rw [hcoe, span_cone_eq_ker_perp hi (hσ.of_isFaceOf F.isFaceOf)]
  obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi F.isFaceOf
  refine ⟨fun huv m hm ↦ ?_, fun h ↦ AffineExtendedTrop.ext fun m ↦ ?_⟩
  · have hm_zero : ∀ y ∈ F.toPointedCone, hi.realCharacter m y = 0 :=
      ((hσ.of_isFaceOf F.isFaceOf).forall_realCharacter_eq_zero_iff_coneSublattice_le_ker hi m).mpr
        hm
    have hmF : m ∈ dualSemigroup hi F.toPointedCone :=
      (mem_dualSemigroup hi m).mpr fun y hy ↦ (hm_zero y hy).ge
    have hmF' : m ∈ dualSemigroup hi
        (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀))) := by
      rw [hcut]; exact hmF
    obtain ⟨k, hk⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm₀ hmF'
    let m_k : dualSemigroup hi σ := ⟨m + k • m₀, hk⟩
    let m_0 : dualSemigroup hi σ := ⟨m₀, hm₀⟩
    have hm₀_zero : ∀ y ∈ F, hi.realCharacter m_0.1 y = 0 := fun _ hy ↦
      realCharacter_eq_zero_of_inf_ker_eq hi hcut hy
    have hmk_zero : ∀ y ∈ F, hi.realCharacter m_k.1 y = 0 := fun y hy ↦ by
      change hi.realCharacter (m + k • m₀) y = 0
      rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, hm_zero y hy,
        hm₀_zero y hy, smul_zero, add_zero]
    have h1 := DFunLike.congr_fun huv m_k
    have h2 := DFunLike.congr_fun huv m_0
    rw [vadd_apply, vadd_apply, tropDistinguishedPoint_apply_of_eq_zero hi F hmk_zero,
      add_zero, add_zero, WithTop.coe_inj] at h1
    rw [vadd_apply, vadd_apply, tropDistinguishedPoint_apply_of_eq_zero hi F hm₀_zero,
      add_zero, add_zero, WithTop.coe_inj] at h2
    change hi.realCharacter (m + k • m₀) u = hi.realCharacter (m + k • m₀) v at h1
    change hi.realCharacter m₀ u = hi.realCharacter m₀ v at h2
    rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, h2] at h1
    rw [map_sub, sub_eq_zero]; linarith
  · by_cases hm : ∀ y ∈ F, hi.realCharacter m.1 y = 0
    · have hker : coneSublattice i F.toPointedCone ≤ m.1.ker :=
        ((hσ.of_isFaceOf F.isFaceOf).forall_realCharacter_eq_zero_iff_coneSublattice_le_ker
          hi m.1).mp hm
      have hsub := h m.1 hker
      rw [map_sub, sub_eq_zero] at hsub
      simp [vadd_apply, tropDistinguishedPoint_apply_of_eq_zero hi F hm, hsub]
    · simp [vadd_apply, tropDistinguishedPoint_apply_of_ne_zero hi F hm]

/-- Forward orbit map `(V ⧸ Submodule.span ℝ (F : Set V)) → tropConeStratum hi F` sending `[v]` to
`v +ᵥ tropDistinguishedPoint hi F`. -/
noncomputable def tropConeStratumOrbitMap (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face)
    (q : V ⧸ Submodule.span ℝ (F : Set V)) : tropConeStratum hi F :=
  ⟨Quotient.liftOn' q (fun v ↦ v +ᵥ tropDistinguishedPoint hi F) fun u v huv ↦
      (vadd_tropDistinguishedPoint_eq_iff hi hσ F u v).mpr
        ((Submodule.span ℝ (F : Set V)).quotientRel_def.mp huv),
   Quotient.inductionOn' q fun v ↦
      (vadd_mem_tropConeStratum_iff hi F v).mpr (tropDistinguishedPoint_mem_tropConeStratum hi F)⟩

/-- Evaluation of `tropConeStratumOrbitMap hi hσ F` at a quotient class `[v]`. -/
@[simp] theorem coe_tropConeStratumOrbitMap_mk (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face) (v : V) :
    (tropConeStratumOrbitMap hi hσ F (Submodule.Quotient.mk v)).1 =
      v +ᵥ tropDistinguishedPoint hi F := rfl

/-- Non-vacuity witness: if `V` is nontrivial and `⊥` is a face of a lattice-rational cone `σ`,
then the minimal affine tropical cone stratum `tropConeStratum hi ⟨⊥, hbot⟩` is nontrivial. -/
theorem nontrivial_tropConeStratum_bot [Nontrivial V] (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (hbot : (⊥ : PointedCone ℝ V).IsFaceOf σ) :
    Nontrivial (tropConeStratum hi ⟨⊥, hbot⟩) := by
  let F0 : σ.Face := ⟨⊥, hbot⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨⟨⟨u +ᵥ tropDistinguishedPoint hi F0,
      (vadd_mem_tropConeStratum_iff hi F0 u).mpr
        (tropDistinguishedPoint_mem_tropConeStratum hi F0)⟩,
    ⟨v +ᵥ tropDistinguishedPoint hi F0,
      (vadd_mem_tropConeStratum_iff hi F0 v).mpr
        (tropDistinguishedPoint_mem_tropConeStratum hi F0)⟩,
    fun heq ↦ huv ?_⟩⟩
  have hsub := (vadd_tropDistinguishedPoint_eq_iff hi hσ F0 u v).mp (congrArg Subtype.val heq)
  have hspan : Submodule.span ℝ (F0 : Set V) = ⊥ := by
    change Submodule.span ℝ ((⊥ : PointedCone ℝ V) : Set V) = ⊥; simp
  rw [hspan, Submodule.mem_bot, sub_eq_zero] at hsub
  exact hsub

private lemma realCharacter_sum_eq_untopD_of_mem_tropConeStratum (hi : IsIntegralLattice i)
    (F : σ.Face) {ι : Type*} [Fintype ι] {μ : ι → N →+ ℤ} {k : ι → ℕ} {m₀ : N →+ ℤ}
    (hm₀ : m₀ ∈ dualSemigroup hi σ) (hm₀_zero : ∀ y ∈ F, hi.realCharacter m₀ y = 0)
    (hk : ∀ j, μ j + k j • m₀ ∈ dualSemigroup hi σ)
    (hμk_zero : ∀ j, ∀ y ∈ F, hi.realCharacter (μ j + k j • m₀) y = 0)
    {x : tropConeStratum hi F} {m : dualSemigroup hi σ}
    (hm : ∀ y ∈ F, hi.realCharacter m.1 y = 0) (c : ι → ℤ) (hm_eq : m.1 = ∑ j, c j • μ j) :
    ∑ j, (c j : ℝ) *
        ((x.1 ⟨μ j + k j • m₀, hk j⟩).untopD 0 - (k j : ℝ) * (x.1 ⟨m₀, hm₀⟩).untopD 0) =
      (x.1 m).untopD 0 := by
  let el_j : ι → dualSemigroup hi σ := fun j ↦ ⟨μ j + k j • m₀, hk j⟩
  let el_0 : dualSemigroup hi σ := ⟨m₀, hm₀⟩
  have h_untop_m0 : x.1 el_0 = (((x.1 el_0).untopD 0 : ℝ) : WithTop ℝ) :=
    (coe_untopD_zero ((x.2 el_0).mpr hm₀_zero)).symm
  have h_untop_j : ∀ j, x.1 (el_j j) = (((x.1 (el_j j)).untopD 0 : ℝ) : WithTop ℝ) := fun j ↦
    (coe_untopD_zero ((x.2 (el_j j)).mpr (hμk_zero j))).symm
  have h_untop_m : x.1 m = (((x.1 m).untopD 0 : ℝ) : WithTop ℝ) :=
    (coe_untopD_zero ((x.2 m).mpr hm)).symm
  let posPart : ι → ℕ := fun j ↦ (c j).toNat
  let negPart : ι → ℕ := fun j ↦ (-c j).toNat
  have hz_split : ∀ j, c j = (posPart j : ℤ) - (negPart j : ℤ) := fun j ↦ by
    simp only [posPart, negPart]; omega
  let Kpos : ℕ := ∑ j, posPart j * k j
  let Kneg : ℕ := ∑ j, negPart j * k j
  have hrel_S : m + Kpos • el_0 + ∑ j, negPart j • el_j j =
      Kneg • el_0 + ∑ j, posPart j • el_j j := by
    apply Subtype.ext; ext n
    have heval : ∀ u : dualSemigroup hi σ, u.1 n =
        (AddMonoidHom.eval n).comp (dualSemigroup hi σ).subtype u := fun _ ↦ rfl
    rw [heval, heval, map_add, map_add, map_add, map_nsmul, map_nsmul, map_sum, map_sum]
    have hm_n : (AddMonoidHom.eval n).comp (dualSemigroup hi σ).subtype m =
        ∑ j, ((posPart j : ℤ) - (negPart j : ℤ)) * μ j n := by
      change m.1 n = _
      rw [hm_eq, show (∑ j, c j • μ j) n = AddMonoidHom.eval n (∑ j, c j • μ j) from rfl, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (c j • μ j) n = _
        rw [AddMonoidHom.zsmul_apply, zsmul_eq_mul, hz_split j]; simp
    have helj_n : ∀ f : ι → ℕ,
        ∑ j, (AddMonoidHom.eval n).comp (dualSemigroup hi σ).subtype (f j • el_j j) =
          ∑ j, ((f j : ℤ) * μ j n + (f j : ℤ) * (k j : ℤ) * m₀ n) := fun f ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_nsmul, nsmul_eq_mul]
        change (f j : ℤ) * (μ j n + (k j • m₀) n) = _
        rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul]; ring
    rw [hm_n, show (AddMonoidHom.eval n).comp (dualSemigroup hi σ).subtype el_0 = m₀ n from rfl,
      helj_n, helj_n]
    simp only [nsmul_eq_mul, Kpos, Kneg, Nat.cast_sum, Nat.cast_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  have hx_rel := congrArg x.1 hrel_S
  have hx_sum : ∀ f : ι → ℕ, x.1 (∑ j, f j • el_j j) =
      (((∑ j, (f j : ℝ) * (x.1 (el_j j)).untopD 0) : ℝ) : WithTop ℝ) := fun f ↦ by
    rw [map_sum]
    have hterm : ∀ j, x.1 (f j • el_j j) =
        (((f j : ℝ) * (x.1 (el_j j)).untopD 0 : ℝ) : WithTop ℝ) := fun j ↦ by
      rw [map_nsmul]; conv_lhs => rw [h_untop_j j]
      exact nsmul_coe_withTop _ _
    simp only [hterm, ← WithTop.coe_sum]
  rw [map_add, map_add, map_add, map_nsmul, map_nsmul, hx_sum, hx_sum] at hx_rel
  conv at hx_rel => lhs; arg 1; arg 1; rw [h_untop_m]
  conv at hx_rel => lhs; arg 1; arg 2; rw [h_untop_m0]
  conv at hx_rel => rhs; arg 1; rw [h_untop_m0]
  rw [nsmul_coe_withTop, nsmul_coe_withTop, ← WithTop.coe_add, ← WithTop.coe_add,
    ← WithTop.coe_add, WithTop.coe_inj, show (Kpos : ℝ) = ∑ j, (posPart j : ℝ) * (k j : ℝ) by
      simp [Kpos], show (Kneg : ℝ) = ∑ j, (negPart j : ℝ) * (k j : ℝ) by simp [Kneg]] at hx_rel
  rw [show ∑ j, (c j : ℝ) * ((x.1 (el_j j)).untopD 0 - (k j : ℝ) * (x.1 el_0).untopD 0) =
      ∑ j, ((posPart j : ℝ) - (negPart j : ℝ)) *
        ((x.1 (el_j j)).untopD 0 - (k j : ℝ) * (x.1 el_0).untopD 0) from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (c j : ℝ) = (posPart j : ℝ) - (negPart j : ℝ) by exact_mod_cast hz_split j]]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc] at hx_rel ⊢
  linarith

end OrbitMap

section TopologicalOrbit

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Continuity of the orbit map `tropConeStratumOrbitMap hi hσ F`. -/
theorem continuous_tropConeStratumOrbitMap (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face) :
    Continuous (tropConeStratumOrbitMap hi hσ F) := by
  have hval : Continuous (fun q : V ⧸ Submodule.span ℝ (F : Set V) ↦
      (tropConeStratumOrbitMap hi hσ F q).1) :=
    Continuous.quotient_liftOn'
      (continuous_vadd.comp (continuous_id.prodMk continuous_const)) _
  exact Continuous.subtype_mk hval _

end TopologicalOrbit

section TopologicalOrbitInv

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Existence of the continuous inverse `(tropConeStratum hi F) → (V ⧸ Submodule.span ℝ F)`. -/
theorem exists_continuous_inverse_tropConeStratum (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face) :
    ∃ bwd : tropConeStratum hi F → (V ⧸ Submodule.span ℝ (F : Set V)),
      Function.LeftInverse bwd (tropConeStratumOrbitMap hi hσ F) ∧
      Function.RightInverse bwd (tropConeStratumOrbitMap hi hσ F) ∧ Continuous bwd := by
  classical
  let S := Submodule.span ℝ (F : Set V)
  let _ := hi.free; let _ := hi.finite
  have := hi.finiteDimensional
  let Q := N ⧸ coneSublattice i F.toPointedCone
  have : Module.Finite ℤ Q :=
    Module.Finite.of_surjective
      (QuotientAddGroup.mk' (coneSublattice i F.toPointedCone)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  let π : N →ₗ[ℤ] Q := (QuotientAddGroup.mk' (coneSublattice i F.toPointedCone)).toIntLinearMap
  obtain ⟨sec, hsec⟩ :=
    Module.projective_lifting_property π LinearMap.id (QuotientAddGroup.mk'_surjective _)
  let b := Module.Free.chooseBasis ℤ Q
  have : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := inferInstance
  obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi F.isFaceOf
  have hm₀_zero : ∀ y ∈ F, hi.realCharacter m₀ y = 0 := fun _ hy ↦
    realCharacter_eq_zero_of_inf_ker_eq hi hcut hy
  let μ : Module.Free.ChooseBasisIndex ℤ Q → N →+ ℤ := fun j ↦
    (b.coord j).toAddMonoidHom.comp (QuotientAddGroup.mk' (coneSublattice i F.toPointedCone))
  have hμF : ∀ j, μ j ∈ dualSemigroup hi
      (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀))) := fun j ↦ by
    rw [hcut]
    exact (hσ.of_isFaceOf F.isFaceOf).comp_mk'_mem_dualSemigroup hi (b.coord j).toAddMonoidHom
  choose k hk using fun j ↦ exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm₀ (hμF j)
  have hμk_zero : ∀ j, ∀ y ∈ F, hi.realCharacter (μ j + k j • m₀) y = 0 := fun j y hy ↦ by
    rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply,
      (hσ.of_isFaceOf F.isFaceOf).realCharacter_comp_mk'_eq_zero hi _ hy, hm₀_zero y hy,
      smul_zero, add_zero]
  let el_j : Module.Free.ChooseBasisIndex ℤ Q → dualSemigroup hi σ :=
    fun j ↦ ⟨μ j + k j • m₀, hk j⟩
  let el_0 : dualSemigroup hi σ := ⟨m₀, hm₀⟩
  let coord : tropConeStratum hi F → (Module.Free.ChooseBasisIndex ℤ Q → ℝ) := fun x j ↦
    (x.1 (el_j j)).untopD 0 - (k j : ℝ) * (x.1 el_0).untopD 0
  have hcoord_cont : Continuous coord := continuous_pi fun j ↦
    ((WithTop.continuousOn_untopD 0).comp_continuous
      ((AffineExtendedTrop.continuous_eval _).comp continuous_subtype_val)
      fun x ↦ (x.2 (el_j j)).mpr (hμk_zero j)).sub
    (continuous_const.mul ((WithTop.continuousOn_untopD 0).comp_continuous
      ((AffineExtendedTrop.continuous_eval _).comp continuous_subtype_val)
      fun x ↦ (x.2 el_0).mpr hm₀_zero))
  let liftVec : (Module.Free.ChooseBasisIndex ℤ Q → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c ↦ ∑ j, c j • i (sec (b j))
      map_add' := fun c d ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_smul] }
  let bwd : tropConeStratum hi F → (V ⧸ S) := fun x ↦ S.mkQ (liftVec (coord x))
  have hμ_lift : ∀ c j, hi.realCharacter (μ j) (liftVec c) = c j := fun c j ↦ by
    simp only [liftVec, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      hi.realCharacter_apply, smul_eq_mul]
    have hterm : ∀ l, c l * (μ j (sec (b l)) : ℝ) = if l = j then c j else 0 := fun l ↦ by
      have hπs : π (sec (b l)) = b l := LinearMap.congr_fun hsec (b l)
      have hmk : μ j (sec (b l)) = if l = j then 1 else 0 := by
        change b.coord j (π (sec (b l))) = _
        rw [hπs, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
      rw [hmk]; split_ifs with hlj <;> simp [hlj]
    simp [hterm]
  have hm_basis_rep : ∀ (m : N →+ ℤ) (hm : coneSublattice i F.toPointedCone ≤ m.ker),
      m = ∑ j, QuotientAddGroup.lift _ m hm (b j) • μ j := fun m hm ↦ by
    let mQ : Q →+ ℤ := QuotientAddGroup.lift _ m hm
    ext n
    rw [show m n = mQ (π n) from rfl, (b.sum_repr (π n)).symm, map_sum,
      show (∑ j, mQ (b j) • μ j) n = AddMonoidHom.eval n (∑ j, mQ (b j) • μ j) from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change mQ (b.repr (π n) j • b j) = (mQ (b j) • μ j) n
    rw [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, zsmul_eq_mul]
    change (b.repr (π n) j : ℤ) * mQ (b j) = mQ (b j) * b.coord j (π n)
    rw [Module.Basis.coord_apply, mul_comm]
  have hleft : Function.LeftInverse bwd (tropConeStratumOrbitMap hi hσ F) := fun q ↦ by
    refine Quotient.inductionOn' q fun w ↦ ?_
    rw [show (Quotient.mk'' w : V ⧸ S) = Submodule.Quotient.mk w from rfl]
    change Submodule.Quotient.mk
        (liftVec (coord (tropConeStratumOrbitMap hi hσ F (Submodule.Quotient.mk w)))) =
      Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq, show S = Submodule.span ℝ (F.toPointedCone : Set V) from rfl,
      span_cone_eq_ker_perp hi (hσ.of_isFaceOf F.isFaceOf)]
    intro m hm
    have hcoord_w : ∀ j,
        coord (tropConeStratumOrbitMap hi hσ F (Submodule.Quotient.mk w)) j =
          hi.realCharacter (μ j) w := fun j ↦ by
      change ((tropConeStratumOrbitMap hi hσ F (Submodule.Quotient.mk w)).1 (el_j j)).untopD 0 -
        (k j : ℝ) *
          ((tropConeStratumOrbitMap hi hσ F (Submodule.Quotient.mk w)).1 el_0).untopD 0 = _
      rw [coe_tropConeStratumOrbitMap_mk, vadd_apply, vadd_apply,
        tropDistinguishedPoint_apply_of_eq_zero hi F (hμk_zero j),
        tropDistinguishedPoint_apply_of_eq_zero hi F hm₀_zero, add_zero, add_zero,
        WithTop.untopD_coe, WithTop.untopD_coe]
      change hi.realCharacter (μ j + k j • m₀) w - (k j : ℝ) * hi.realCharacter m₀ w = _
      rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
      ring
    rw [map_sub, hm_basis_rep m hm, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply, hμ_lift, hcoord_w]
  have hright : Function.RightInverse bwd (tropConeStratumOrbitMap hi hσ F) := fun x ↦ by
    refine Subtype.ext (AffineExtendedTrop.ext fun m ↦ ?_)
    change (liftVec (coord x) +ᵥ tropDistinguishedPoint hi F) m = x.1 m
    by_cases hm : ∀ y ∈ F, hi.realCharacter m.1 y = 0
    · rw [vadd_apply, tropDistinguishedPoint_apply_of_eq_zero hi F hm, add_zero,
        (coe_untopD_zero ((x.2 m).mpr hm)).symm, WithTop.coe_inj]
      have hker : coneSublattice i F.toPointedCone ≤ m.1.ker :=
        ((hσ.of_isFaceOf F.isFaceOf).forall_realCharacter_eq_zero_iff_coneSublattice_le_ker
          hi m.1).mp hm
      let mQ : Q →+ ℤ := QuotientAddGroup.lift _ m.1 hker
      have hm_eq : m.1 = ∑ j, mQ (b j) • μ j := hm_basis_rep m.1 hker
      have hreal_m : hi.realCharacter m.1 (liftVec (coord x)) =
          ∑ j, (mQ (b j) : ℝ) * coord x j := by
        rw [hm_eq, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_zsmul, LinearMap.smul_apply, hμ_lift, zsmul_eq_mul]
      rw [hreal_m]
      exact realCharacter_sum_eq_untopD_of_mem_tropConeStratum hi F hm₀ hm₀_zero hk hμk_zero hm
        (fun j ↦ mQ (b j)) hm_eq
    · rw [vadd_apply, tropDistinguishedPoint_apply_of_ne_zero hi F hm, WithTop.add_top]
      exact (not_ne_iff.mp fun hne ↦ hm ((x.2 m).mp hne)).symm
  exact ⟨bwd, hleft, hright,
    continuous_quot_mk.comp (liftVec.continuous_of_finiteDimensional.comp hcoord_cont)⟩

end TopologicalOrbitInv

section TopologicalOrbitHomeo

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- `V`-equivariant homeomorphism `(V ⧸ Submodule.span ℝ (F : Set V)) ≃ₜ tropConeStratum hi F`
sending `[v]` to `v +ᵥ tropDistinguishedPoint hi F`. -/
noncomputable def tropConeStratumHomeomorph (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face) :
    (V ⧸ Submodule.span ℝ (F : Set V)) ≃ₜ tropConeStratum hi F where
  toFun := tropConeStratumOrbitMap hi hσ F
  invFun := (exists_continuous_inverse_tropConeStratum hi hσ F).choose
  left_inv := (exists_continuous_inverse_tropConeStratum hi hσ F).choose_spec.1
  right_inv := (exists_continuous_inverse_tropConeStratum hi hσ F).choose_spec.2.1
  continuous_toFun := continuous_tropConeStratumOrbitMap hi hσ F
  continuous_invFun := (exists_continuous_inverse_tropConeStratum hi hσ F).choose_spec.2.2

/-- Evaluation of `tropConeStratumHomeomorph hi hσ F` at a quotient class `[v]`. -/
@[simp] theorem coe_tropConeStratumHomeomorph_mk (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : σ.Face) (v : V) :
    (tropConeStratumHomeomorph hi hσ F (Submodule.Quotient.mk v)).1 =
      v +ᵥ tropDistinguishedPoint hi F := rfl

/-- Surjectivity of the `V`-orbit map onto `tropConeStratum hi F`. -/
theorem exists_vadd_tropDistinguishedPoint_eq (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) {F : σ.Face} {x : AffineExtendedTrop (dualSemigroup hi σ)}
    (hx : x ∈ tropConeStratum hi F) :
    ∃ v : V, v +ᵥ tropDistinguishedPoint hi F = x := by
  obtain ⟨q, hq⟩ := (tropConeStratumHomeomorph hi hσ F).surjective ⟨x, hx⟩
  refine Quotient.inductionOn' q (fun v hv ↦ ⟨v, ?_⟩) hq
  exact congrArg Subtype.val hv

/-- Closure of an affine tropical cone stratum:
`closure (tropConeStratum hi F) = ⋃ G ≥ F, tropConeStratum hi G`. -/
theorem closure_tropConeStratum (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ)
    (F : σ.Face) :
    closure (tropConeStratum hi F) = ⋃ (G : σ.Face) (_ : F ≤ G), tropConeStratum hi G := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun G hFG x hxG ↦ ?_)
  · obtain ⟨G, hxG, _⟩ := existsUnique_mem_tropConeStratum hi hσ x
    refine Set.mem_iUnion₂.mpr ⟨G, ?_, hxG⟩
    by_contra hnot
    obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi G.isFaceOf
    have hm₀_not_F : ¬ ∀ y ∈ F, hi.realCharacter m₀ y = 0 := fun hall ↦ hnot fun y hy ↦ by
      have hmem : y ∈ σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀)) :=
        ⟨F.isFaceOf.le hy, hall y hy⟩
      rw [hcut] at hmem; exact hmem
    let U : Set (AffineExtendedTrop (dualSemigroup hi σ)) := {z | z ⟨m₀, hm₀⟩ ≠ ⊤}
    have hU : IsOpen U := isOpen_ne_fun (AffineExtendedTrop.continuous_eval _) continuous_const
    have hxU : x ∈ U := (hxG ⟨m₀, hm₀⟩).mpr fun _ hy ↦
      realCharacter_eq_zero_of_inf_ker_eq hi hcut hy
    obtain ⟨z, hzU, hzF⟩ := mem_closure_iff.mp hx U hU hxU
    exact absurd ((hzF ⟨m₀, hm₀⟩).mp hzU) hm₀_not_F
  · obtain ⟨v, rfl⟩ := exists_vadd_tropDistinguishedPoint_eq hi hσ hxG
    obtain ⟨sG, hsG⟩ := isLatticeRational_iff.mp (hσ.of_isFaceOf G.isFaceOf)
    let u : V := ∑ n ∈ sG, i n
    have huG : u ∈ G := by
      have hu' : u ∈ PointedCone.hull ℝ (i '' (sG : Set N)) :=
        Submodule.sum_mem _ fun n hn ↦ PointedCone.subset_hull ⟨n, hn, rfl⟩
      rwa [← hsG] at hu'
    have hm_u : ∀ m : dualSemigroup hi σ,
        (∀ y ∈ G, hi.realCharacter m.1 y = 0) ↔ hi.realCharacter m.1 u = 0 := fun m ↦ by
      refine ⟨fun hm ↦ hm u huG, fun hmu y hy ↦ ?_⟩
      have hnonneg : ∀ n ∈ sG, 0 ≤ hi.realCharacter m.1 (i n) := fun n hn ↦
        (mem_dualSemigroup hi m.1).mp m.2
          (G.isFaceOf.le (hsG ▸ PointedCone.subset_hull ⟨n, hn, rfl⟩))
      have hsum0 : ∑ n ∈ sG, hi.realCharacter m.1 (i n) = 0 := by
        simpa [u, map_sum] using hmu
      have hn0 : ∀ n ∈ sG, hi.realCharacter m.1 (i n) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
      have hy_hull : y ∈ PointedCone.hull ℝ (i '' (sG : Set N)) := hsG ▸ hy
      have hsub_ker : i '' (sG : Set N) ⊆ LinearMap.ker (hi.realCharacter m.1) := by
        rintro _ ⟨n, hn, rfl⟩; exact hn0 n hn
      exact Submodule.span_le.mpr hsub_ker (PointedCone.hull_le_span ℝ _ hy_hull)
    have htend : Tendsto (fun t : ℝ ↦ (v + t • u) +ᵥ tropDistinguishedPoint hi F)
        atTop (𝓝 (v +ᵥ tropDistinguishedPoint hi G)) := by
      rw [(AffineExtendedTrop.isInducing_coeFn).tendsto_nhds_iff, tendsto_pi_nhds]
      intro m
      change Tendsto (fun t : ℝ ↦
          ((hi.realCharacter m.1 (v + t • u) : ℝ) : WithTop ℝ) + tropDistinguishedPoint hi F m)
        atTop (𝓝 (((hi.realCharacter m.1 v : ℝ) : WithTop ℝ) + tropDistinguishedPoint hi G m))
      by_cases hmG : ∀ y ∈ G, hi.realCharacter m.1 y = 0
      · have hmF : ∀ y ∈ F, hi.realCharacter m.1 y = 0 := fun y hy ↦ hmG y (hFG hy)
        have hmu : hi.realCharacter m.1 u = 0 := (hm_u m).mp hmG
        simp [tropDistinguishedPoint_apply_of_eq_zero hi G hmG,
          tropDistinguishedPoint_apply_of_eq_zero hi F hmF, map_add, map_smul, hmu]
      · rw [tropDistinguishedPoint_apply_of_ne_zero hi G hmG, WithTop.add_top]
        by_cases hmF : ∀ y ∈ F, hi.realCharacter m.1 y = 0
        · rw [tropDistinguishedPoint_apply_of_eq_zero hi F hmF]
          simp only [add_zero, map_add, map_smul, smul_eq_mul]
          have hpos : 0 < hi.realCharacter m.1 u := lt_of_le_of_ne
            ((mem_dualSemigroup hi m.1).mp m.2 (G.isFaceOf.le huG))
            (Ne.symm ((hm_u m).not.mp hmG))
          have hlim : Tendsto (fun t : ℝ ↦ hi.realCharacter m.1 v + t * hi.realCharacter m.1 u)
              atTop atTop :=
            tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hpos)
          exact (WithTop.tendsto_coe_atTop (ι := ℝ)).comp hlim
        · simp [tropDistinguishedPoint_apply_of_ne_zero hi F hmF]
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun t ↦
      (vadd_mem_tropConeStratum_iff hi F (v + t • u)).mpr
        (tropDistinguishedPoint_mem_tropConeStratum hi F))

/-- Reverse closure order on affine tropical strata:
`tropConeStratum hi G ⊆ closure (tropConeStratum hi F) ↔ F ≤ G`. -/
theorem tropConeStratum_subset_closure_iff (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F G : σ.Face) :
    tropConeStratum hi G ⊆ closure (tropConeStratum hi F) ↔ F ≤ G := by
  rw [closure_tropConeStratum hi hσ F]
  refine ⟨fun h ↦ ?_, fun hFG x hx ↦ Set.mem_iUnion₂.mpr ⟨G, hFG, hx⟩⟩
  have hmem := h (tropDistinguishedPoint_mem_tropConeStratum hi G)
  obtain ⟨H, hFH, hGH⟩ := Set.mem_iUnion₂.mp hmem
  have heq : G = H :=
    (existsUnique_mem_tropConeStratum hi hσ _).unique
      (tropDistinguishedPoint_mem_tropConeStratum hi G) hGH
  exact heq ▸ hFH

/-- For the zero cone `⊥`, `ofVector hi ⊥ : V → AffineExtendedTrop (dualSemigroup hi ⊥)` is a
homeomorphism. -/
noncomputable def botHomeomorphVector (hi : IsIntegralLattice i) :
    V ≃ₜ AffineExtendedTrop (dualSemigroup hi (⊥ : PointedCone ℝ V)) := by
  have := hi.finiteDimensional
  let h0 : IsLatticeRational i (⊥ : PointedCone ℝ V) := isLatticeRational_bot i
  let Ftop : (⊥ : PointedCone ℝ V).Face := ⊤
  have hspan : Submodule.span ℝ (Ftop : Set V) = ⊥ := by
    change Submodule.span ℝ ((⊥ : PointedCone ℝ V) : Set V) = ⊥; simp
  have : IsClosed ((Submodule.span ℝ (Ftop : Set V)).toAddSubgroup : Set V) :=
    (Submodule.span ℝ (Ftop : Set V)).isClosed_of_finiteDimensional
  have : T2Space (V ⧸ Submodule.span ℝ (Ftop : Set V)) :=
    inferInstanceAs (T2Space (V ⧸ (Submodule.span ℝ (Ftop : Set V)).toAddSubgroup))
  have huniv : tropConeStratum hi Ftop = Set.univ := by
    ext x
    simp only [mem_tropConeStratum, Set.mem_univ, iff_true]
    intro m
    have hneg : -m.1 ∈ dualSemigroup hi (⊥ : PointedCone ℝ V) := by simp
    have h0_sum : m + ⟨-m.1, hneg⟩ = 0 := Subtype.ext (add_neg_cancel _)
    refine ⟨fun _ y hy ↦ ?_, fun _ htop ↦ ?_⟩
    · rw [show y = 0 by simpa using Ftop.isFaceOf.le hy, map_zero]
    · have hadd : x m + x ⟨-m.1, hneg⟩ = 0 := by rw [← map_add, h0_sum, map_zero]
      rw [htop, WithTop.top_add] at hadd
      exact WithTop.top_ne_coe hadd
  let e1 : V ≃L[ℝ] (V ⧸ Submodule.span ℝ (Ftop : Set V)) :=
    (Submodule.quotEquivOfEqBot _ hspan).symm.toContinuousLinearEquiv
  exact (e1.toHomeomorph.trans (tropConeStratumHomeomorph hi h0 Ftop)).trans
    ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _))

/-- `botHomeomorphVector hi` acts as the tropical torus embedding `ofVector hi ⊥`. -/
@[simp] theorem botHomeomorphVector_apply (hi : IsIntegralLattice i) (v : V) :
    botHomeomorphVector hi v = ofVector hi ⊥ v := by
  ext m
  have hm : ∀ y ∈ (⊤ : (⊥ : PointedCone ℝ V).Face), hi.realCharacter m.1 y = 0 := fun y hy ↦ by
    rw [show y = 0 by simpa using (⊤ : (⊥ : PointedCone ℝ V).Face).isFaceOf.le hy, map_zero]
  change (tropConeStratumHomeomorph hi (isLatticeRational_bot i) (⊤ : (⊥ : PointedCone ℝ V).Face)
    (Submodule.Quotient.mk v)).1 m = ofVector hi ⊥ v m
  rw [coe_tropConeStratumHomeomorph_mk, vadd_apply,
    tropDistinguishedPoint_apply_of_eq_zero hi _ hm, add_zero, ofVector_apply]

/-- For any toric cone `σ`, `ofVector hi σ : V → Trop(S_σ)` is an open topological embedding onto
`tropConeStratum hi ⟨⊥, hσ.salient.bot_isFaceOf⟩`. -/
theorem IsToricCone.isOpenEmbedding_ofVector (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    IsOpenEmbedding (ofVector hi σ) := by
  have heq : ofVector hi σ =
      faceExtendedTropMap hi hσ.salient.bot_isFaceOf ∘ botHomeomorphVector hi := by
    ext v m; simp [botHomeomorphVector_apply]
  rw [heq]
  exact (hσ.rational.isOpenEmbedding_faceExtendedTropMap hi hσ.salient.bot_isFaceOf).comp
    (botHomeomorphVector hi).isOpenEmbedding

/-- The image of `ofVector hi σ` equals the minimal stratum `tropConeStratum hi ⟨⊥, _⟩`. -/
theorem IsToricCone.range_ofVector (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    Set.range (ofVector hi σ) = tropConeStratum hi ⟨⊥, hσ.salient.bot_isFaceOf⟩ := by
  let F0 : σ.Face := ⟨⊥, hσ.salient.bot_isFaceOf⟩
  have heq : ∀ v : V, ofVector hi σ v = v +ᵥ tropDistinguishedPoint hi F0 := fun v ↦
    AffineExtendedTrop.ext fun m ↦ by
      have hm : ∀ y ∈ F0, hi.realCharacter m.1 y = 0 := fun y hy ↦ by
        have hy0 : y = 0 := by change y ∈ (⊥ : PointedCone ℝ V) at hy; simpa using hy
        rw [hy0, map_zero]
      rw [vadd_apply, tropDistinguishedPoint_apply_of_eq_zero hi F0 hm, add_zero, ofVector_apply]
  change Set.range (ofVector hi σ) = tropConeStratum hi F0
  ext x
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ heq v ▸ (vadd_mem_tropConeStratum_iff hi F0 v).mpr
    (tropDistinguishedPoint_mem_tropConeStratum hi F0), fun hx ↦ ?_⟩
  obtain ⟨v, rfl⟩ := exists_vadd_tropDistinguishedPoint_eq hi hσ.rational hx
  exact ⟨v, heq v⟩

/-- For any toric cone `σ`, `ofVector hi σ : V → Trop(S_σ)` has dense range. -/
theorem IsToricCone.denseRange_ofVector (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    DenseRange (ofVector hi σ) := by
  rw [DenseRange, Dense, hσ.range_ofVector hi, closure_tropConeStratum hi hσ.rational]
  intro x
  obtain ⟨G, hxG, _⟩ := existsUnique_mem_tropConeStratum hi hσ.rational x
  have hle : (⟨⊥, hσ.salient.bot_isFaceOf⟩ : σ.Face) ≤ G := fun y hy ↦ by
    have hy0 : y = 0 := by change y ∈ (⊥ : PointedCone ℝ V) at hy; simpa using hy
    rw [hy0]; exact G.toPointedCone.zero_mem
  exact Set.mem_iUnion₂.mpr ⟨G, hle, hxG⟩

end TopologicalOrbitHomeo

end TauCeti.Toric
