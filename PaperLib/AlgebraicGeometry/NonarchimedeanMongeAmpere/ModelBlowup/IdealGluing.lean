module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Ideal Sheaf Gluing and Local-to-Global Finite Generation

Establishes affine-cover gluing of compatible families of ideals on a quasi-compact scheme with
affine intersections (`idealSheaf_glue_of_finite_affineCover`) and local-to-global propagation of
finite generation (`idealSheaf_fg_of_affineCover`).

## Main declarations

- `AlgebraicGeometry.isAffineHom_ι_of_forall_inf`: affineness of open immersions from affine opens
  when pairwise intersections of affine opens are affine.
- `AlgebraicGeometry.idealSheaf_glue_of_finite_affineCover`: gluing compatible ideals on a finite
  affine cover into a global `IdealSheafData`.
- `AlgebraicGeometry.idealSheaf_fg_of_affineCover`: propagation of finite generation of an
  `IdealSheafData` from an affine cover to all affine opens.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

/-! ### Section 2: Ideal Sheaf Gluing and Local-to-Global Finite Generation -/

section IdealSheafGluing

/-- If intersections of affine opens of `𝒳` are affine, every affine open immersion `U.ι` is
affine (hence quasi-compact). -/
theorem isAffineHom_ι_of_forall_inf {𝒳 : Scheme.{u}}
    (hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1)) (U : 𝒳.affineOpens) :
    IsAffineHom U.1.ι := by
  refine ⟨fun V hV ↦ ?_⟩
  rw [← U.1.ι.isAffineOpen_iff_of_isOpenImmersion]
  have himg : U.1.ι ''ᵁ (U.1.ι ⁻¹ᵁ V) = U.1 ⊓ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hxU, hxV⟩; exact ⟨⟨x, hxU⟩, hxV, rfl⟩
  rw [himg]
  exact hinf U ⟨V, hV⟩

/-- Glue compatible ideals on a finite affine cover of a scheme with affine intersections of affine
opens into a global `IdealSheafData`. -/
theorem idealSheaf_glue_of_finite_affineCover {𝒳 : Scheme.{u}}
    (hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1))
    {ι : Type*} [Finite ι] (𝒰 : ι → 𝒳.affineOpens) (I : ∀ i, Ideal Γ(𝒳, (𝒰 i).1))
    (hcompat : ∀ (i k : ι) (W : 𝒳.affineOpens) (hWi : W.1 ≤ (𝒰 i).1) (hWk : W.1 ≤ (𝒰 k).1),
      (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
        (I k).map (𝒳.presheaf.map (homOfLE hWk).op).hom) :
    ∃ ℐ : 𝒳.IdealSheafData, ∀ i : ι, ℐ.ideal (𝒰 i) = I i := by
  have haff_ι : ∀ i : ι, IsAffineHom (𝒰 i).1.ι := fun i ↦ isAffineHom_ι_of_forall_inf hinf (𝒰 i)
  let ℐᵢ (i : ι) : 𝒳.IdealSheafData :=
    (Scheme.IdealSheafData.ofIdealTop ((I i).map (𝒰 i).1.topIso.inv.hom)).map (𝒰 i).1.ι
  refine ⟨⨅ i : ι, ℐᵢ i, fun k ↦ ?_⟩
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  have hterm : ∀ i : ι,
      (ℐᵢ i).ideal (𝒰 k) =
        ((I i).map (𝒳.presheaf.map
          (homOfLE (inf_le_left : (𝒰 i).1 ⊓ (𝒰 k).1 ≤ (𝒰 i).1)).op).hom).comap
          (𝒳.presheaf.map
            (homOfLE (inf_le_right : (𝒰 i).1 ⊓ (𝒰 k).1 ≤ (𝒰 k).1)).op).hom := by
    intro i
    have : IsAffineHom (𝒰 i).1.ι := haff_ι i
    have hpre : IsAffineOpen ((𝒰 i).1.ι ⁻¹ᵁ (𝒰 k).1) :=
      (show IsAffineOpen (𝒰 k).1 from (𝒰 k).2).preimage (𝒰 i).1.ι
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
    let W : 𝒳.affineOpens := ⟨(𝒰 i).1 ⊓ (𝒰 k).1, hinf (𝒰 i) (𝒰 k)⟩
    have himg : (𝒰 i).1.ι ''ᵁ ((𝒰 i).1.ι ⁻¹ᵁ (𝒰 k).1) = W.1 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨hx1, hx2⟩; exact ⟨⟨x, hx1⟩, hx2, rfl⟩
    let eW : Γ(𝒳, W.1) ≅ Γ(𝒳, (𝒰 i).1.ι ''ᵁ ((𝒰 i).1.ι ⁻¹ᵁ (𝒰 k).1)) :=
      𝒳.presheaf.mapIso (eqToIso himg).op
    have h1 : (𝒰 i).1.topIso.inv ≫
        (𝒰 i).1.toScheme.presheaf.map (homOfLE (le_top : (𝒰 i).1.ι ⁻¹ᵁ (𝒰 k).1 ≤ ⊤)).op =
        𝒳.presheaf.map (homOfLE (inf_le_left : W.1 ≤ (𝒰 i).1)).op ≫ eW.hom := by
      dsimp only [eW]
      change 𝒳.presheaf.map (eqToHom (𝒰 i).1.ι_image_top).op ≫
          𝒳.presheaf.map (homOfLE (show (𝒰 i).1.ι ''ᵁ ((𝒰 i).1.ι ⁻¹ᵁ (𝒰 k).1) ≤ (𝒰 i).1.ι ''ᵁ ⊤
            from Set.image_mono (le_top : (𝒰 i).1.ι ⁻¹ᵁ (𝒰 k).1 ≤ ⊤))).op =
        𝒳.presheaf.map (homOfLE (inf_le_left : W.1 ≤ (𝒰 i).1)).op ≫
          𝒳.presheaf.map (eqToIso himg).op.hom
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
    have h2 : (𝒰 i).1.ι.app (𝒰 k).1 =
        𝒳.presheaf.map (homOfLE (inf_le_right : W.1 ≤ (𝒰 k).1)).op ≫ eW.hom := by
      dsimp only [eW]
      rw [Scheme.Opens.ι_app, Functor.mapIso_hom, ← Functor.map_comp]
      exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
    have h_cancel : ∀ {A B C D : CommRingCat.{u}} (f : A ⟶ B) (g : C ⟶ B) (e : B ≅ D)
        (J : Ideal A), Ideal.comap (g ≫ e.hom).hom (Ideal.map (f ≫ e.hom).hom J) =
          Ideal.comap g.hom (Ideal.map f.hom J) := by
      intro A B C D f g e J
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.comap_comap,
        Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso e.hom)]
    rw [← CommRingCat.hom_comp, h1, h2]
    exact h_cancel _ _ eW (I i)
  apply le_antisymm
  · refine iInf_le_of_le k ?_
    rw [hterm k]
    have hself : (𝒰 k).1 ⊓ (𝒰 k).1 = (𝒰 k).1 := inf_idem _
    have hleft_eq : (homOfLE (inf_le_left : (𝒰 k).1 ⊓ (𝒰 k).1 ≤ (𝒰 k).1)) =
        (eqToIso hself).hom := Subsingleton.elim _ _
    rw [hleft_eq, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (𝒳.presheaf.map (eqToIso hself).hom.op))]
  · refine le_iInf fun i ↦ ?_
    rw [hterm i, hcompat i k ⟨(𝒰 i).1 ⊓ (𝒰 k).1, hinf (𝒰 i) (𝒰 k)⟩ inf_le_left inf_le_right]
    exact Ideal.le_comap_map

/-- If an ideal sheaf `ℐ` is finitely generated on every chart of an affine open cover of `𝒳`,
then `ℐ.ideal W` is finitely generated on every affine open `W` of `𝒳`. -/
theorem idealSheaf_fg_of_affineCover {𝒳 : Scheme.{u}} (ℐ : 𝒳.IdealSheafData)
    {ι : Type*} (𝒰 : ι → 𝒳.affineOpens) (hcov : ⨆ i, (𝒰 i).1 = ⊤)
    (hfg : ∀ i : ι, (ℐ.ideal (𝒰 i)).FG) (W : 𝒳.affineOpens) :
    (ℐ.ideal W).FG := by
  classical
  have hloc : ∀ x : W.1, ∃ (i : ι) (f : Γ(𝒳, W.1)) (g : Γ(𝒳, (𝒰 i).1)),
      𝒳.basicOpen f = 𝒳.basicOpen g ∧ x.1 ∈ 𝒳.basicOpen f := by
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x.1))
    obtain ⟨f, g, hfg_eq, hxf⟩ := exists_basicOpen_le_affine_inter W.2 (𝒰 i).2 x.1 ⟨x.2, hi⟩
    exact ⟨i, f, g, hfg_eq, hxf⟩
  choose i₀ f₀ g₀ hfg_eq hx₀ using hloc
  have hcomp : IsCompact (W.1 : Set 𝒳) := W.2.isCompact
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun x : W.1 ↦ (𝒳.basicOpen (f₀ x) : Set 𝒳))
    (fun x ↦ (𝒳.basicOpen (f₀ x)).isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx₀ ⟨y, hy⟩⟩)
  have hspan_top : Ideal.span (Set.range fun r : F ↦ f₀ r.1) = ⊤ := by
    rw [← W.2.self_le_iSup_basicOpen_iff]
    intro y hy
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hy)
    exact Opens.mem_iSup.mpr ⟨⟨f₀ x, ⟨⟨x, hxF⟩, rfl⟩⟩, hyx⟩
  -- For each `r : F`, lift finite generators of `ℐ.ideal (D(f₀ r))` to `ℐ.ideal W`.
  have hlift : ∀ r : F, ∃ T : Finset Γ(𝒳, W.1),
      (T : Set Γ(𝒳, W.1)) ⊆ ℐ.ideal W ∧
      (Ideal.span (T : Set Γ(𝒳, W.1))).map
        (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (f₀ r.1))).op).hom =
        ℐ.ideal (𝒳.affineBasicOpen (f₀ r.1)) := by
    intro r
    have hfg_g : (ℐ.ideal (𝒳.affineBasicOpen (g₀ r.1))).FG := by
      rw [← ℐ.map_ideal (U := 𝒳.affineBasicOpen (g₀ r.1)) (V := 𝒰 (i₀ r.1))
        (𝒳.basicOpen_le (g₀ r.1))]
      exact (hfg (i₀ r.1)).map _
    have hfg_f : (ℐ.ideal (𝒳.affineBasicOpen (f₀ r.1))).FG := by
      have heq_aff : 𝒳.affineBasicOpen (f₀ r.1) = 𝒳.affineBasicOpen (g₀ r.1) :=
        Subtype.ext (hfg_eq r.1)
      rw [heq_aff]
      exact hfg_g
    obtain ⟨S, hS⟩ := hfg_f
    let : Algebra Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) :=
      (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (f₀ r.1))).op).hom.toAlgebra
    have : IsLocalization.Away (f₀ r.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) :=
      W.2.isLocalization_basicOpen (f₀ r.1)
    have hmapW : (ℐ.ideal W).map
        (algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1))) =
        ℐ.ideal (𝒳.affineBasicOpen (f₀ r.1)) :=
      ℐ.map_ideal (U := 𝒳.affineBasicOpen (f₀ r.1)) (V := W) (𝒳.basicOpen_le (f₀ r.1))
    let S' : Finset Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) := S
    have hS' : Ideal.span (S' : Set Γ(𝒳, 𝒳.basicOpen (f₀ r.1))) =
        ℐ.ideal (𝒳.affineBasicOpen (f₀ r.1)) := hS
    have hmem : ∀ s : S', ∃ a ∈ ℐ.ideal W, ∃ k : ℕ,
        algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) a =
          algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) (f₀ r.1) ^ k * s.1 := by
      intro s
      have hs : s.1 ∈ (ℐ.ideal W).map (algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1))) := by
        rw [hmapW, ← hS']; exact Ideal.subset_span s.2
      obtain ⟨⟨⟨a, ha⟩, ⟨u, k, hk⟩⟩, has⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (f₀ r.1))
          Γ(𝒳, 𝒳.basicOpen (f₀ r.1))).mp hs
      refine ⟨a, ha, k, ?_⟩
      simpa only [← hk, map_pow, Algebra.smul_def, mul_comm] using has.symm
    choose a ha k hak using hmem
    let T : Finset Γ(𝒳, W.1) := S'.attach.image a
    refine ⟨T, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
      exact ha s
    · apply le_antisymm
      · rw [← hmapW]
        exact Ideal.map_mono (Ideal.span_le.mpr fun x hx ↦ by
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx; exact ha s)
      · rw [← hS', Ideal.span_le]
        intro s hs
        have hunit : IsUnit (algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) (f₀ r.1)) :=
          IsLocalization.Away.algebraMap_isUnit (f₀ r.1)
        obtain ⟨u, hu⟩ := hunit.pow (k ⟨s, hs⟩)
        have hmem_a : algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) (a ⟨s, hs⟩) ∈
            (Ideal.span (T : Set Γ(𝒳, W.1))).map
              (algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1))) :=
          Ideal.mem_map_of_mem _ (Ideal.subset_span
            (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩))
        have hs_eq : s = (u⁻¹ : _) *
            algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) (a ⟨s, hs⟩) := by
          rw [hak ⟨s, hs⟩, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hs_eq]
        exact Ideal.mul_mem_left _ _ hmem_a
  choose T hT_sub hT_map using hlift
  let Tall : Finset Γ(𝒳, W.1) := Finset.univ.biUnion T
  refine ⟨Tall, le_antisymm ?_ ?_⟩
  · refine Ideal.span_le.mpr fun x hx ↦ ?_
    obtain ⟨r, -, hxr⟩ := Finset.mem_biUnion.mp hx
    exact hT_sub r hxr
  · intro x hx
    have hpow : ∀ r : F, ∃ n : ℕ, f₀ r.1 ^ n * x ∈ Ideal.span (Tall : Set Γ(𝒳, W.1)) := by
      intro r
      let : Algebra Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) :=
        (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (f₀ r.1))).op).hom.toAlgebra
      have : IsLocalization.Away (f₀ r.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) :=
        W.2.isLocalization_basicOpen (f₀ r.1)
      have hx_loc : algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) x ∈
          (Ideal.span (Tall : Set Γ(𝒳, W.1))).map
            (algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1))) := by
        have hx1 : algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) x ∈
            ℐ.ideal (𝒳.affineBasicOpen (f₀ r.1)) := by
          rw [← ℐ.map_ideal (U := 𝒳.affineBasicOpen (f₀ r.1)) (V := W) (𝒳.basicOpen_le (f₀ r.1))]
          exact Ideal.mem_map_of_mem _ hx
        rw [← hT_map r] at hx1
        exact Ideal.map_mono (Ideal.span_mono fun y hy ↦
          Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hy⟩)) hx1
      obtain ⟨⟨⟨b, hb⟩, ⟨u, n, hn⟩⟩, hbx⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (f₀ r.1))
          Γ(𝒳, 𝒳.basicOpen (f₀ r.1))).mp hx_loc
      have heq_loc : algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) (f₀ r.1 ^ n * x) =
          algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (f₀ r.1)) b := by
        simpa only [← hn, map_mul, map_pow, Algebra.smul_def, mul_comm] using hbx
      obtain ⟨⟨v, m, hm⟩, hvm⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers (f₀ r.1))
          Γ(𝒳, 𝒳.basicOpen (f₀ r.1))).mp heq_loc
      refine ⟨m + n, ?_⟩
      rw [pow_add, mul_assoc]
      have hvm' : f₀ r.1 ^ m * (f₀ r.1 ^ n * x) = f₀ r.1 ^ m * b := by
        simpa only [← hm] using hvm
      rw [hvm']
      exact Ideal.mul_mem_left _ _ hb
    choose n hn using hpow
    let N : ℕ := Finset.univ.sup n
    have hpowN : ∀ r : F, f₀ r.1 ^ N * x ∈ Ideal.span (Tall : Set Γ(𝒳, W.1)) := by
      intro r
      have hle : n r ≤ N := Finset.le_sup (Finset.mem_univ r)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hn r)
    have hrad : (Ideal.span (Set.range fun r : F ↦ f₀ r.1 ^ N)).radical = ⊤ := by
      rw [eq_top_iff, ← hspan_top, Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      exact ⟨N, Ideal.subset_span ⟨r, rfl⟩⟩
    have htopN : Ideal.span (Set.range fun r : F ↦ f₀ r.1 ^ N) = ⊤ :=
      Ideal.radical_eq_top.mp hrad
    have h1 : (1 : Γ(𝒳, W.1)) ∈ Ideal.span (Set.range fun r : F ↦ f₀ r.1 ^ N) := by
      rw [htopN]; exact Submodule.mem_top
    rw [← mul_one x]
    have hmul_mem : ∀ y ∈ Ideal.span (Set.range fun r : F ↦ f₀ r.1 ^ N),
        x * y ∈ Ideal.span (Tall : Set Γ(𝒳, W.1)) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨r, rfl⟩
        rw [mul_comm]; exact hpowN r
      · rw [mul_zero]; exact Ideal.zero_mem _
      · intro u v _ _ hu hv
        rw [mul_add]; exact Ideal.add_mem _ hu hv
      · intro c u _ hu
        rw [smul_eq_mul, ← mul_assoc, mul_comm x c, mul_assoc]
        exact Ideal.mul_mem_left _ _ hu
    exact hmul_mem 1 h1

end IdealSheafGluing

end AlgebraicGeometry
