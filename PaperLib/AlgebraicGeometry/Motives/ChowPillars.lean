module

public import PaperLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
public import PaperLib.AlgebraicGeometry.Motives.ChowMotive
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Canonical Pillars for Grothendieck's Chow Motives and Projective Hypersurfaces

Let `k` be a field. Building on the category `AlgebraicGeometry.SmProj k` (`SmProj.lean`),
rational Chow group pushforwards/pullbacks (`ChowGroup/ProperPushforward.lean`,
`ChowGroup/FlatPullback.lean`), and the correspondence envelope
`PaperLib.AlgebraicGeometry.ChowMotivesOf`
(`ChowMotive.lean`) constructed under standard Lean axioms, this leaf pillar module:

1. Constructs under standard Lean axioms the unconditional fundamental rational Chow class
   `PaperLib.AlgebraicGeometry.SmProj.fundamentalRationalChow X` (for arbitrary `X : SmProj k`,
   without extra `[Nonempty]` or `[IsIntegral]` assumptions), the transpose graph correspondence
   `PaperLib.AlgebraicGeometry.transposeGraphRationalClass`, the covariant graph correspondence
   `PaperLib.AlgebraicGeometry.covariantGraphRationalClass`, and the geometric pinning predicate
   `PaperLib.AlgebraicGeometry.IsFultonCorrespondenceRing` identifying Fulton's correspondence
   ring operations (`graphMap`, `idCorr`, unitors, associator, braiding, `coev`, `ev`,
   `tensorCorr` on graphs, and `comp` compatibility with flat pullback, fundamental classes,
   proper pushforward, covariant graph composition, and zero-cycle degree).
2. States the published geometric pillar
   `PaperLib.AlgebraicGeometry.fulton_chowMotive_and_hypersurface_pillars` instantiating Fulton's
   rational Chow correspondence ring `R : ChowCorrespondenceRing k` satisfying
   `IsFultonCorrespondenceRing k R` together with its five fundamental geometric consequences on
   `ChowMotivesOf R`:
   - **Artin `0`-motives** and **Kimura's theorem for curves**
     (`kimura_zero_and_curve_chowMotive_structure`);
   - **Katsura–Shioda–Manin motivic blowup dominance**
     (`katsuraShioda_manin_blowup_dominance_chowMotive`);
   - **Abelian-type motive of cyclic quartic K3 surfaces** (`cyclicQuarticK3_isAbelianTypeMotive`);
   - **Lefschetz–Kleiman odd-hypersurface Chow–Künneth decomposition**
     (`lefschetz_odd_hypersurface_chowKunneth`).
3. Proves unmarked base-case, non-degeneracy, joint-hypothesis non-vacuity, and hypothesis-sharpness
   results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including
   nonvanishing of `transposeGraphRationalClass` / `covariantGraphRationalClass` and rejection of
   degenerate (`0`- or `2 •`-scaled) correspondence rings by `IsFultonCorrespondenceRing`.

## Main definitions

* `PaperLib.AlgebraicGeometry.SmProj.prodMap`,
  `PaperLib.AlgebraicGeometry.SmProj.prodAssocIso`,
  `PaperLib.AlgebraicGeometry.SmProj.fundamentalRationalChow`,
  `PaperLib.AlgebraicGeometry.transposeGraphRationalClass`,
  `PaperLib.AlgebraicGeometry.covariantGraphRationalClass`,
  `PaperLib.AlgebraicGeometry.IsFultonCorrespondenceRing`
* `PaperLib.AlgebraicGeometry.fultonCorrespondenceRing`,
  `PaperLib.AlgebraicGeometry.ChowMotives`,
  `PaperLib.AlgebraicGeometry.chowMotiveFunctor`,
  `PaperLib.AlgebraicGeometry.SmProj.chowMotive`,
  `PaperLib.AlgebraicGeometry.SmProj.chowMotiveIsoOfIso`,
  `PaperLib.AlgebraicGeometry.SmProj.chowMotiveSpecIso`,
  `PaperLib.AlgebraicGeometry.SmProj.chowMotiveProdIso`,
  `PaperLib.AlgebraicGeometry.chowTateLineBundle`,
  `PaperLib.AlgebraicGeometry.curveChowMotives`,
  `PaperLib.AlgebraicGeometry.SmProj.chowCycleLinearEquiv`,
  `PaperLib.AlgebraicGeometry.endTensorUnitChowMotivesRingEquiv`,
  `PaperLib.AlgebraicGeometry.SmProj.chowMotivePoincareDualityIso`

## Main results

* **Geometric Chow & sharpness (standard Lean axioms)**:
  `PaperLib.AlgebraicGeometry.SmProj.fundamentalRationalChow_ne_zero`,
  `PaperLib.AlgebraicGeometry.transposeGraphRationalClass_ne_zero`,
  `PaperLib.AlgebraicGeometry.covariantGraphRationalClass_ne_zero`,
  `PaperLib.AlgebraicGeometry.IsFultonCorrespondenceRing.graphMap_toSpec_ne_zero`,
  `PaperLib.AlgebraicGeometry.IsFultonCorrespondenceRing.graphMap_toSpec_ne_two_smul`,
  `PaperLib.AlgebraicGeometry.IsFultonCorrespondenceRing.idCorr_ne_zero`,
  `PaperLib.AlgebraicGeometry.motiveOf_spec_abelianType_and_kimuraFiniteDim`,
  `PaperLib.AlgebraicGeometry.shioda_split_degree_one_zero_summand_counterexample`,
  `PaperLib.AlgebraicGeometry.even_dim_spec_not_hasOddHypersurfaceSymmetrizer`,
  `PaperLib.AlgebraicGeometry.mem_curveChowMotivesOf_iff`
* **Published geometric pillar (`megatheorem`)**:
  `PaperLib.AlgebraicGeometry.fulton_chowMotive_and_hypersurface_pillars`
* **Canonical interfaces and `@[megatheorem_corollary]` consequences**:
  `PaperLib.AlgebraicGeometry.fultonCorrespondenceRing_isFulton`,
  `PaperLib.AlgebraicGeometry.fulton_manin_chow_correspondence_ring`,
  `PaperLib.AlgebraicGeometry.SmProj.chowMotiveIsoOfIso_refl`,
  `PaperLib.AlgebraicGeometry.mem_curveChowMotives_iff`,
  `PaperLib.AlgebraicGeometry.negligibleIdeal_hom_chowTateLine_eq_bot`,
  `PaperLib.AlgebraicGeometry.isEvenLineObject_chowTateLine_one`,
  `PaperLib.AlgebraicGeometry.SmProj.not_isZero_chowMotive`,
  `PaperLib.AlgebraicGeometry.kimura_zero_and_curve_chowMotive_structure`,
  `PaperLib.AlgebraicGeometry.isAbelianTypeMotive_of_dim_eq_zero`,
  `PaperLib.AlgebraicGeometry.isAbelianTypeMotive_of_dim_eq_one`,
  `PaperLib.AlgebraicGeometry.isKimuraFiniteDim_of_isAbelianTypeMotive`,
  `PaperLib.AlgebraicGeometry.isKimuraFiniteDim_of_dim_eq_zero`,
  `PaperLib.AlgebraicGeometry.isKimuraFiniteDim_of_dim_eq_one`,
  `PaperLib.AlgebraicGeometry.katsuraShioda_manin_blowup_dominance_chowMotive`,
  `PaperLib.AlgebraicGeometry.katsuraShioda_manin_blowup_dominance_chowMotive_of_two_le`,
  `PaperLib.AlgebraicGeometry.isAbelianTypeMotive_hypersurfaceOfGeTwo_split`,
  `PaperLib.AlgebraicGeometry.isAbelianTypeMotive_hypersurfaceOfGeTwo_split_of_two_le`,
  `PaperLib.AlgebraicGeometry.isKimuraFiniteDim_hypersurfaceOfGeTwo_split`,
  `PaperLib.AlgebraicGeometry.isKimuraFiniteDim_hypersurfaceOfGeTwo_split_of_two_le`,
  `PaperLib.AlgebraicGeometry.cyclicQuarticK3_isAbelianTypeMotive`,
  `PaperLib.AlgebraicGeometry.cyclicQuarticK3_isKimuraFiniteDim`,
  `PaperLib.AlgebraicGeometry.lefschetz_odd_hypersurface_chowKunneth`,
  `PaperLib.AlgebraicGeometry.hasOddHypersurfaceChowKunneth_hypersurfaceOfGeTwo`

## References

* W. Fulton (1998), *Intersection Theory*, 2nd ed., Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **2**, Springer, Ch. 8, Prop. 6.7(e), §16.1 (`doi:10.1007/978-1-4612-1700-8`,
  ISBN `978-0-387-98549-7`).
* Yu. I. Manin (1968), "Correspondences, motifs and monoidal transformations", *Mat. Sb. (N.S.)*
  **77**(119), no. 4, 475–507 (English transl.: *Math. USSR-Sb.* **6** (1968), no. 4, 439–470,
  `doi:10.1070/SM1968v006n04ABEH001070`).
* A. J. Scholl (1994), "Classical motives", *Motives (Seattle, WA, 1991)*, Proc. Sympos. Pure
  Math. **55**, Part 1, AMS, 163–187 (`doi:10.1090/pspum/055.1/1265529`).
* S.-I. Kimura (2005), "Chow groups are finite dimensional, in some sense", *Math. Ann.* **331**,
  no. 1, 173–201, Cor. 4.2, Cor. 4.4, Prop. 6.6 (`doi:10.1007/s00208-004-0577-3`).
* T. Shioda and T. Katsura (1979), "On Fermat varieties", *Tohoku Math. J.* (2) **31**, no. 1,
  97–115, Remark 1.10 (`doi:10.2748/tmj/1178229881`).
* B. van Geemen (2000), "Kuga–Satake varieties and the Hodge conjecture", *The Arithmetic and
  Geometry of Algebraic Cycles (Banff, AB, 1998)*, NATO Sci. Ser. C Math. Phys. Sci. **548**,
  Kluwer, 51–82, Example 11.3 (`doi:10.1007/978-94-011-4098-0_3`).
* U. Schlickewei (2010), "The Hodge conjecture for self-products of certain K3 surfaces",
  *J. Algebra* **324**, no. 3, 507–529, Theorem 2 (`doi:10.1016/j.jalgebra.2010.04.017`).
* C. Pedrini (2012), "On the finite dimensionality of a K3 surface", *Manuscripta Math.* **138**,
  no. 1–2, 59–72, Proposition 5.3 (`doi:10.1007/s00229-011-0483-4`).
* R. Laterveer (2016), "A family of K3 surfaces having finite-dimensional motive", *Arch. Math.
  (Basel)* **106**, no. 6, 515–524, Theorem 2 (`doi:10.1007/s00013-016-0899-x`).
* S. L. Kleiman (1968), "Algebraic cycles and the Weil conjectures", *Dix Exposés sur la
  Cohomologie des Schémas*, Adv. Stud. Pure Math. **3**, North-Holland, 359–386.
* J. P. Murre, J. Nagel, and C. A. M. Peters (2013), *Lectures on the Theory of Pure Motives*,
  Univ. Lecture Ser. **61**, AMS, Proposition 2.2.1 & Ch. 7 (`doi:10.1090/ulect/061`).
-/

public section

open scoped TensorProduct ZeroObject
open scoped PaperLib.CategoryTheory.Idempotents PaperLib.CategoryTheory.Idempotents.Karoubi
open CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open AlgebraicGeometry PaperLib.AlgebraicGeometry.HigherChow PaperLib.CategoryTheory

namespace PaperLib.AlgebraicGeometry

universe u

/-! ### 1. Geometric Chow Primitives and Fulton's Correspondence Ring Specification -/

section GeometricPrimitives

variable {k : Type u} [Field k]

/-- Every `k`-morphism `f : Y ⟶ X` in `SmProj k` is proper. -/
theorem SmProj.isProper_hom {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X) : IsProper f.hom := by
  have h : f.hom ≫ (X.scheme ↘ Spec (.of k)) = (Y.scheme ↘ Spec (.of k)) := f.isOver.comp_over
  have : IsProper (f.hom ≫ (X.scheme ↘ Spec (.of k))) := h.symm ▸ inferInstance
  exact IsProper.of_comp f.hom (X.scheme ↘ Spec (.of k))

/-- Every `k`-morphism `f : Y ⟶ X` in `SmProj k` is separated. -/
theorem SmProj.isSeparated_hom {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X) :
    IsSeparated f.hom :=
  (SmProj.isProper_hom f).toIsSeparated

/-- Every `k`-morphism `f : Y ⟶ X` in `SmProj k` is locally of finite type. -/
theorem SmProj.locallyOfFiniteType_hom {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X) :
    LocallyOfFiniteType f.hom := by
  have h : f.hom ≫ (X.scheme ↘ Spec (.of k)) = (Y.scheme ↘ Spec (.of k)) := f.isOver.comp_over
  have : LocallyOfFiniteType (f.hom ≫ (X.scheme ↘ Spec (.of k))) := h.symm ▸ inferInstance
  exact locallyOfFiniteType_of_comp f.hom (X.scheme ↘ Spec (.of k))

/-- First projection `(SmProj.fst X Y).hom` is proper. -/
theorem SmProj.isProper_fst (X Y : AlgebraicGeometry.SmProj k) :
    IsProper (AlgebraicGeometry.SmProj.fst X Y).hom :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k))).flip
    inferInstance

/-- Second projection `(SmProj.snd X Y).hom` is proper. -/
theorem SmProj.isProper_snd (X Y : AlgebraicGeometry.SmProj k) :
    IsProper (AlgebraicGeometry.SmProj.snd X Y).hom :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k)))
    inferInstance

/-- First projection `(SmProj.fst X Y).hom` is separated. -/
theorem SmProj.isSeparated_fst (X Y : AlgebraicGeometry.SmProj k) :
    IsSeparated (AlgebraicGeometry.SmProj.fst X Y).hom :=
  (SmProj.isProper_fst X Y).toIsSeparated

/-- Second projection `(SmProj.snd X Y).hom` is separated. -/
theorem SmProj.isSeparated_snd (X Y : AlgebraicGeometry.SmProj k) :
    IsSeparated (AlgebraicGeometry.SmProj.snd X Y).hom :=
  (SmProj.isProper_snd X Y).toIsSeparated

/-- Graph immersion `(f, id_Y) : Y ⟶ X.prod Y` is a closed immersion of schemes. -/
theorem SmProj.isClosedImmersion_prodLift_left {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X) :
    IsClosedImmersion (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom := by
  have := SmProj.isSeparated_snd X Y
  exact Scheme.Hom.isClosedImmersion_of_comp_eq_id _
    (congrArg AlgebraicGeometry.SmProj.Hom.hom (AlgebraicGeometry.SmProj.prodLift_snd f (𝟙 Y)))

/-- Graph immersion `(id_X, g) : X ⟶ X.prod Y` is a closed immersion of schemes. -/
theorem SmProj.isClosedImmersion_prodLift_right {X Y : AlgebraicGeometry.SmProj k} (g : X ⟶ Y) :
    IsClosedImmersion (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom := by
  have := SmProj.isSeparated_fst X Y
  exact Scheme.Hom.isClosedImmersion_of_comp_eq_id _
    (congrArg AlgebraicGeometry.SmProj.Hom.hom (AlgebraicGeometry.SmProj.prodLift_fst (𝟙 X) g))

/-- Functorial product morphism `f ×_k g : X₁.prod X₂ ⟶ Y₁.prod Y₂` in `SmProj k`. -/
@[expose] noncomputable def SmProj.prodMap {X₁ Y₁ X₂ Y₂ : AlgebraicGeometry.SmProj k}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : X₁.prod X₂ ⟶ Y₁.prod Y₂ :=
  AlgebraicGeometry.SmProj.prodLift
    (AlgebraicGeometry.SmProj.fst X₁ X₂ ≫ f)
    (AlgebraicGeometry.SmProj.snd X₁ X₂ ≫ g)

/-- Canonical associativity isomorphism `(X.prod Y).prod Z ≅ X.prod (Y.prod Z)` in `SmProj k`. -/
@[expose] noncomputable def SmProj.prodAssocIso (X Y Z : AlgebraicGeometry.SmProj k) :
    (X.prod Y).prod Z ≅ X.prod (Y.prod Z) where
  hom := AlgebraicGeometry.SmProj.prodLift
    (AlgebraicGeometry.SmProj.fst (X.prod Y) Z ≫ AlgebraicGeometry.SmProj.fst X Y)
    (AlgebraicGeometry.SmProj.prodLift
      (AlgebraicGeometry.SmProj.fst (X.prod Y) Z ≫ AlgebraicGeometry.SmProj.snd X Y)
      (AlgebraicGeometry.SmProj.snd (X.prod Y) Z))
  inv := AlgebraicGeometry.SmProj.prodLift
    (AlgebraicGeometry.SmProj.prodLift
      (AlgebraicGeometry.SmProj.fst X (Y.prod Z))
      (AlgebraicGeometry.SmProj.snd X (Y.prod Z) ≫ AlgebraicGeometry.SmProj.fst Y Z))
    (AlgebraicGeometry.SmProj.snd X (Y.prod Z) ≫ AlgebraicGeometry.SmProj.snd Y Z)
  hom_inv_id := AlgebraicGeometry.SmProj.hom_ext_prod
    (AlgebraicGeometry.SmProj.hom_ext_prod
      (by simp)
      (by
        simp only [Category.assoc, AlgebraicGeometry.SmProj.prodLift_fst,
          AlgebraicGeometry.SmProj.prodLift_snd]
        rw [← Category.assoc]
        simp))
    (by
      simp only [Category.assoc, AlgebraicGeometry.SmProj.prodLift_snd]
      rw [← Category.assoc]
      simp)
  inv_hom_id := AlgebraicGeometry.SmProj.hom_ext_prod
    (by
      simp only [Category.assoc, AlgebraicGeometry.SmProj.prodLift_fst]
      rw [← Category.assoc]
      simp)
    (AlgebraicGeometry.SmProj.hom_ext_prod
      (by
        simp only [Category.assoc, AlgebraicGeometry.SmProj.prodLift_fst,
          AlgebraicGeometry.SmProj.prodLift_snd]
        rw [← Category.assoc]
        simp)
      (by simp))

private theorem pointsOfDimension_of_coheight_eq_zero_of_isPureDimensional
    (d : ℕ) (X : Scheme.{u}) (h : TauCeti.IsPureDimensional d X)
    (x : X) (hx : Order.coheight x = 0) :
    x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X d := by
  have hxMax : IsMax x := Order.coheight_eq_zero.mp hx
  have hle_spec : ∀ a b : X, a ≤ b ↔ b ⤳ a := fun _ _ ↦ AlgebraicGeometry.Scheme.le_iff_specializes
  have hZmem : closure ({x} : Set X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_maximals_closed]
    refine ⟨⟨isClosed_closure, isIrreducible_singleton.closure⟩, ?_⟩
    intro t ⟨htc, hti⟩ hsub
    obtain ⟨y, hy⟩ := QuasiSober.sober hti htc
    rw [← hy] at hsub ⊢
    have hxy : y ⤳ x := specializes_iff_closure_subset.mpr hsub
    have hle : x ≤ y := (hle_spec x y).mpr hxy
    have hyx : y ≤ x := hxMax hle
    exact specializes_iff_closure_subset.mp ((hle_spec y x).mp hyx)
  have hdim : topologicalKrullDim ↑(closure ({x} : Set X)) = (d : WithBot ℕ∞) :=
    (TauCeti.isPureDimensional_iff.mp h) _ hZmem
  let Z : Set X := closure ({x} : Set X)
  have hZ_emb : Topology.IsClosedEmbedding (Subtype.val : Z → X) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  have toFun_spec (y : Set.Iic x) :
      IsIrreducible (Subtype.val ⁻¹' closure {y.1} : Set Z) ∧
        IsClosed (Subtype.val ⁻¹' closure {y.1} : Set Z) := by
    have hyZ : closure {y.1} ⊆ Z := specializes_iff_closure_subset.mp ((hle_spec y.1 x).mp y.2)
    have hEq : closure {((⟨y.1, hyZ (subset_closure rfl)⟩ : Z))} =
        (Subtype.val ⁻¹' closure {y.1} : Set Z) := by
      rw [hZ_emb.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    exact ⟨hEq ▸ isIrreducible_singleton.closure, isClosed_closure.preimage continuous_subtype_val⟩
  let toFun : Set.Iic x → TopologicalSpace.IrreducibleCloseds ↑Z := fun y ↦
    ⟨Subtype.val ⁻¹' closure {y.1}, (toFun_spec y).1, (toFun_spec y).2⟩
  let invFun : TopologicalSpace.IrreducibleCloseds ↑Z → Set.Iic x := fun K ↦
    have hKirr : IsIrreducible (Subtype.val '' (K : Set Z)) :=
      K.isIrreducible.image Subtype.val continuous_subtype_val.continuousOn
    have hKclosed : IsClosed (Subtype.val '' (K : Set Z)) := hZ_emb.isClosedMap _ K.isClosed
    ⟨Classical.choose (QuasiSober.sober hKirr hKclosed), by
      have hy : closure {Classical.choose (QuasiSober.sober hKirr hKclosed)} =
          Subtype.val '' (K : Set Z) :=
        Classical.choose_spec (QuasiSober.sober hKirr hKclosed)
      change Classical.choose (QuasiSober.sober hKirr hKclosed) ≤ x
      rw [hle_spec, specializes_iff_closure_subset, hy]
      exact (Set.image_subset_range Subtype.val _).trans (by simp [Z])⟩
  let e : Set.Iic x ≃o TopologicalSpace.IrreducibleCloseds ↑Z :=
    { toFun, invFun
      left_inv := fun y ↦ Subtype.ext <| by
        change Classical.choose _ = y.1
        have hyZ : closure {y.1} ⊆ Z := specializes_iff_closure_subset.mp ((hle_spec y.1 x).mp y.2)
        have hS : Subtype.val '' ((toFun y : TopologicalSpace.IrreducibleCloseds ↑Z) : Set Z) =
            closure {y.1} :=
          Set.image_preimage_eq_iff.mpr (by simpa using hyZ)
        have hgen2 := Classical.choose_spec (QuasiSober.sober
          ((toFun y).isIrreducible.image Subtype.val continuous_subtype_val.continuousOn)
          (hZ_emb.isClosedMap _ (toFun y).isClosed))
        exact hgen2.eq (hS ▸ isGenericPoint_closure)
      right_inv := fun K ↦ TopologicalSpace.IrreducibleCloseds.ext <| by
        have hKirr := K.isIrreducible.image Subtype.val continuous_subtype_val.continuousOn
        have hKclosed := hZ_emb.isClosedMap _ K.isClosed
        have hy : closure {Classical.choose (QuasiSober.sober hKirr hKclosed)} =
            Subtype.val '' (K : Set Z) :=
          Classical.choose_spec (QuasiSober.sober hKirr hKclosed)
        change (Subtype.val ⁻¹' closure {Classical.choose (QuasiSober.sober hKirr hKclosed)} :
          Set Z) = K
        rw [hy]
        exact Set.preimage_image_eq _ Subtype.val_injective
      map_rel_iff' := fun {y₁ y₂} ↦ by
        have hy₁ : closure {y₁.1} ⊆ Z :=
          specializes_iff_closure_subset.mp ((hle_spec y₁.1 x).mp y₁.2)
        have hy₂ : closure {y₂.1} ⊆ Z :=
          specializes_iff_closure_subset.mp ((hle_spec y₂.1 x).mp y₂.2)
        change (Subtype.val ⁻¹' closure {y₁.1} : Set Z) ⊆
            (Subtype.val ⁻¹' closure {y₂.1} : Set Z) ↔ y₁ ≤ y₂
        rw [← Set.image_subset_image_iff Subtype.val_injective,
          Set.image_preimage_eq_iff.mpr (by simpa using hy₁),
          Set.image_preimage_eq_iff.mpr (by simpa using hy₂),
          ← specializes_iff_closure_subset, ← hle_spec]
        rfl }
  have hkrull : (Order.height x : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
    rw [Order.height_eq_krullDim_Iic, Order.krullDim_eq_of_orderIso e]
    exact hdim
  have hht : Order.height x = (d : ℕ∞) := WithBot.coe_injective hkrull
  exact TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨d, hht, rfl⟩

/-- Every `X : SmProj k` (even without `[Nonempty X.scheme]` or `[IsIntegral X.scheme]`) has its
fundamental cycle in `Chow.cyclesOfDimension X.scheme (X.dim : ℤ)`. -/
theorem SmProj.fundamentalCycle_mem_cyclesOfDimension (X : AlgebraicGeometry.SmProj k) :
    AlgebraicCycle.fundamentalCycle X.scheme ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.scheme (X.dim : ℤ) := by
  have _ : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension X.dim
      (X.scheme ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.of_smoothOfRelativeDimension
      (X.scheme ↘ Spec (.of k))
  have hpur : TauCeti.AlgebraicGeometry.PureRelativeDimension X.dim
      (X.scheme ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension
      (X.scheme ↘ Spec (.of k))
  have hdim : TauCeti.IsPureDimensional X.dim X.scheme :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field
      (X.scheme ↘ Spec (.of k))).mp hpur).2
  exact AlgebraicGeometry.Chow.fundamentalCycle_mem_cyclesOfDimension X.scheme fun x hx ↦
    pointsOfDimension_of_coheight_eq_zero_of_isPureDimensional X.dim X.scheme hdim x hx

/-- Unconditional rational fundamental Chow class `[X]_ℚ ∈ CH_{X.dim}(X)_ℚ` for any
`X : SmProj k`. -/
@[expose] noncomputable def SmProj.fundamentalRationalChow (X : AlgebraicGeometry.SmProj k) :
    rationalChowGroup X.scheme (X.dim : ℤ) :=
  (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
    ⟨AlgebraicCycle.fundamentalCycle X.scheme, SmProj.fundamentalCycle_mem_cyclesOfDimension X⟩

/-- On nonempty integral `X : SmProj k`, `SmProj.fundamentalRationalChow X` coincides with
`X.fundamentalRationalChowClass`. -/
theorem SmProj.fundamentalRationalChow_eq_class (X : AlgebraicGeometry.SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] :
    SmProj.fundamentalRationalChow X = X.fundamentalRationalChowClass := rfl

/-- On nonempty integral `X : SmProj k`, `SmProj.fundamentalRationalChow X` is nonzero. -/
theorem SmProj.fundamentalRationalChow_ne_zero (X : AlgebraicGeometry.SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] :
    SmProj.fundamentalRationalChow X ≠ 0 := by
  rw [SmProj.fundamentalRationalChow_eq_class]
  exact X.fundamentalRationalChowClass_ne_zero

/-- Geometric transpose-graph correspondence `[Γ_f^t]_ℚ ∈ Corr((X, m), (Y, m))` of a `k`-morphism
`f : Y ⟶ X` in `SmProj k`, defined as pushforward of `[Y]_ℚ` along `(f, id_Y) : Y ↪ X ×_k Y`. -/
@[expose] noncomputable def transposeGraphRationalClass {X Y : AlgebraicGeometry.SmProj k}
    (f : Y ⟶ X) (m : ℤ) : TwistedSmProj.Corr ⟨X, m⟩ ⟨Y, m⟩ :=
  have := SmProj.isClosedImmersion_prodLift_left f
  AlgebraicGeometry.Chow.rationalChowGroupCongr (by omega : (Y.dim : ℤ) = (Y.dim : ℤ) + m - m)
    (rationalPushforward (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom (Y.dim : ℤ)
      (SmProj.fundamentalRationalChow Y))

/-- Geometric covariant-graph correspondence `[Γ_g]_ℚ ∈ Corr((X, m), (Y, n))` of a `k`-morphism
`g : X ⟶ Y` in `SmProj k` when `(Y.dim : ℤ) + m - n = X.dim`, defined as pushforward of `[X]_ℚ`
along `(id_X, g) : X ↪ X ×_k Y`. -/
@[expose] noncomputable def covariantGraphRationalClass {X Y : AlgebraicGeometry.SmProj k}
    (g : X ⟶ Y) (m n : ℤ) (hdim : (Y.dim : ℤ) + m - n = X.dim) :
    TwistedSmProj.Corr ⟨X, m⟩ ⟨Y, n⟩ :=
  have := SmProj.isClosedImmersion_prodLift_right g
  AlgebraicGeometry.Chow.rationalChowGroupCongr hdim.symm
    (rationalPushforward (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom (X.dim : ℤ)
      (SmProj.fundamentalRationalChow X))

/-- When `X = Y` and `m = n`, the covariant graph of `𝟙 X` equals the transpose graph of `𝟙 X`. -/
theorem covariantGraphRationalClass_self_id (X : AlgebraicGeometry.SmProj k) (m : ℤ) :
    covariantGraphRationalClass (𝟙 X) m m (by omega) =
      transposeGraphRationalClass (𝟙 X) m := rfl

private lemma rationalProperPushforward_eq_of_eq_id {X : Scheme.{u}} {f : X ⟶ X}
    [IsLocallyNoetherian X] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [f.IsOver (Spec (.of k))] [IsProper f] (h : f = 𝟙 X) {d : ℤ}
    (c : rationalChowGroup X d) :
    AlgebraicGeometry.Chow.rationalProperPushforward k f c = c := by
  have h1 : AlgebraicGeometry.Chow.rationalProperPushforward k f c =
      AlgebraicGeometry.Chow.rationalProperPushforward k (𝟙 X) c := by
    subst h
    rfl
  rw [h1, AlgebraicGeometry.Chow.rationalProperPushforward_id, LinearMap.id_apply]

/-- Pushing `[Γ_f^t]_ℚ` forward along `snd X Y` recovers `[Y]_ℚ` under standard Lean axioms. -/
theorem properPushforward_snd_transposeGraph {X Y : AlgebraicGeometry.SmProj k}
    (f : Y ⟶ X) (m : ℤ) :
    have _ := SmProj.isProper_snd X Y
    have _ : (AlgebraicGeometry.SmProj.snd X Y).hom.IsOver (Spec (.of k)) := inferInstance
    AlgebraicGeometry.Chow.rationalProperPushforward k (AlgebraicGeometry.SmProj.snd X Y).hom
      (AlgebraicGeometry.Chow.rationalChowGroupCongr
        (by omega : (Y.dim : ℤ) + m - m = (Y.dim : ℤ)) (transposeGraphRationalClass f m)) =
      SmProj.fundamentalRationalChow Y := by
  have _ := SmProj.isClosedImmersion_prodLift_left f
  have _ := SmProj.isProper_hom (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y))
  have _ := SmProj.isProper_snd X Y
  have hcomp : (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom ≫
      (AlgebraicGeometry.SmProj.snd X Y).hom = 𝟙 Y.scheme :=
    congrArg AlgebraicGeometry.SmProj.Hom.hom (AlgebraicGeometry.SmProj.prodLift_snd f (𝟙 Y))
  dsimp only [transposeGraphRationalClass]
  have heq :
      (AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by omega : (Y.dim : ℤ) + m - m = (Y.dim : ℤ)))
        (AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by omega : (Y.dim : ℤ) = (Y.dim : ℤ) + m - m)
          (rationalPushforward (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom (Y.dim : ℤ)
            (SmProj.fundamentalRationalChow Y))) =
        rationalPushforward (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom (Y.dim : ℤ)
          (SmProj.fundamentalRationalChow Y) := by
    rw [← LinearEquiv.trans_apply, AlgebraicGeometry.Chow.rationalChowGroupCongr_trans,
      AlgebraicGeometry.Chow.rationalChowGroupCongr_rfl, LinearEquiv.refl_apply]
  rw [heq, ← AlgebraicGeometry.Chow.rationalProperPushforward_eq_rationalPushforward k
      (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom,
    ← LinearMap.comp_apply,
    ← AlgebraicGeometry.Chow.rationalProperPushforward_comp k
      (AlgebraicGeometry.SmProj.prodLift f (𝟙 Y)).hom (AlgebraicGeometry.SmProj.snd X Y).hom,
    rationalProperPushforward_eq_of_eq_id hcomp]

/-- For every nonempty integral `Y : SmProj k`, `transposeGraphRationalClass f m ≠ 0`. -/
theorem transposeGraphRationalClass_ne_zero {X Y : AlgebraicGeometry.SmProj k}
    [Nonempty Y.scheme] [IsIntegral Y.scheme] (f : Y ⟶ X) (m : ℤ) :
    transposeGraphRationalClass f m ≠ 0 := fun h0 ↦ by
  have hp := properPushforward_snd_transposeGraph (k := k) f m
  dsimp only at hp
  rw [h0, map_zero, map_zero] at hp
  exact SmProj.fundamentalRationalChow_ne_zero Y hp.symm

/-- Pushing `[Γ_g]_ℚ` forward along `fst X Y` recovers `[X]_ℚ` under standard Lean axioms. -/
theorem properPushforward_fst_covariantGraph {X Y : AlgebraicGeometry.SmProj k}
    (g : X ⟶ Y) (m n : ℤ) (hdim : (Y.dim : ℤ) + m - n = X.dim) :
    have _ := SmProj.isProper_fst X Y
    AlgebraicGeometry.Chow.rationalProperPushforward k (AlgebraicGeometry.SmProj.fst X Y).hom
      (AlgebraicGeometry.Chow.rationalChowGroupCongr hdim
        (covariantGraphRationalClass g m n hdim)) =
      SmProj.fundamentalRationalChow X := by
  have _ := SmProj.isClosedImmersion_prodLift_right g
  have _ := SmProj.isProper_hom (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g)
  have _ := SmProj.isProper_fst X Y
  have hcomp : (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom ≫
      (AlgebraicGeometry.SmProj.fst X Y).hom = 𝟙 X.scheme :=
    congrArg AlgebraicGeometry.SmProj.Hom.hom (AlgebraicGeometry.SmProj.prodLift_fst (𝟙 X) g)
  dsimp only [covariantGraphRationalClass]
  have heq :
      (AlgebraicGeometry.Chow.rationalChowGroupCongr hdim)
        (AlgebraicGeometry.Chow.rationalChowGroupCongr hdim.symm
          (rationalPushforward (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom (X.dim : ℤ)
            (SmProj.fundamentalRationalChow X))) =
        rationalPushforward (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom (X.dim : ℤ)
          (SmProj.fundamentalRationalChow X) := by
    rw [← LinearEquiv.trans_apply, AlgebraicGeometry.Chow.rationalChowGroupCongr_trans,
      AlgebraicGeometry.Chow.rationalChowGroupCongr_rfl, LinearEquiv.refl_apply]
  rw [heq, ← AlgebraicGeometry.Chow.rationalProperPushforward_eq_rationalPushforward k
      (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom,
    ← LinearMap.comp_apply,
    ← AlgebraicGeometry.Chow.rationalProperPushforward_comp k
      (AlgebraicGeometry.SmProj.prodLift (𝟙 X) g).hom (AlgebraicGeometry.SmProj.fst X Y).hom,
    rationalProperPushforward_eq_of_eq_id hcomp]

/-- For every nonempty integral `X : SmProj k`, `covariantGraphRationalClass g m n hdim ≠ 0`. -/
theorem covariantGraphRationalClass_ne_zero {X Y : AlgebraicGeometry.SmProj k}
    [Nonempty X.scheme] [IsIntegral X.scheme] (g : X ⟶ Y) (m n : ℤ)
    (hdim : (Y.dim : ℤ) + m - n = X.dim) :
    covariantGraphRationalClass g m n hdim ≠ 0 := fun h0 ↦ by
  have hp := properPushforward_fst_covariantGraph (k := k) g m n hdim
  dsimp only at hp
  rw [h0, map_zero, map_zero] at hp
  exact SmProj.fundamentalRationalChow_ne_zero X hp.symm

end GeometricPrimitives

/-- **Geometric specification of Fulton's rational Chow correspondence ring** (`Fulton 1998, Ch. 8 &
§16.1`): pins `R : ChowCorrespondenceRing k` to the true geometric transpose graphs `[Γ_f^t]_ℚ`,
diagonal `[Δ_X]_ℚ`, monoidal unitors/associator/braiding, diagonal coevaluation and evaluation
pairings, exterior tensor products of graphs, and intersection-theoretic composition laws with
flat pullback, fundamental classes, proper pushforward, covariant graph composition, and the
zero-cycle degree pairing. -/
structure IsFultonCorrespondenceRing (k : Type u) [Field k]
    (R : ChowCorrespondenceRing k) : Prop where
  /-- `R.graphMap f m` is Fulton's transpose-graph correspondence `[Γ_f^t]_ℚ`. -/
  graphMap_eq :
    ∀ {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X) (m : ℤ),
      R.graphMap f m = transposeGraphRationalClass f m
  /-- `R.assocIso A B C` is induced by the associativity isomorphism of fiber products. -/
  assocIso_hom_eq :
    ∀ (A B C : TwistedSmProj k),
      (R.assocIso A B C).hom =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.prod, add_assoc])
          (transposeGraphRationalClass
            (SmProj.prodAssocIso A.variety B.variety C.variety).inv
            (A.twist + B.twist + C.twist))
  /-- `R.leftUnitorIso A` is induced by `SmProj.specProdIso`. -/
  leftUnitorIso_hom_eq :
    ∀ (A : TwistedSmProj k),
      (R.leftUnitorIso A).hom =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.prod, TwistedSmProj.unit])
          (transposeGraphRationalClass
            (AlgebraicGeometry.SmProj.specProdIso A.variety).inv A.twist)
  /-- `R.rightUnitorIso A` is induced by `SmProj.prodSpecIso`. -/
  rightUnitorIso_hom_eq :
    ∀ (A : TwistedSmProj k),
      (R.rightUnitorIso A).hom =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.prod, TwistedSmProj.unit])
          (transposeGraphRationalClass
            (AlgebraicGeometry.SmProj.prodSpecIso A.variety).inv A.twist)
  /-- `R.braidingIso A B` is induced by the factor-swap isomorphism `SmProj.prodCommIso`. -/
  braidingIso_hom_eq :
    ∀ (A B : TwistedSmProj k),
      (R.braidingIso A B).hom =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.prod, add_comm])
          (transposeGraphRationalClass
            (AlgebraicGeometry.SmProj.prodCommIso A.variety B.variety).inv (A.twist + B.twist))
  /-- `R.coev A` is the diagonal class `[Δ_X]_ℚ` transported to `Spec k ×_k (X ×_k X)`. -/
  coev_eq :
    ∀ (A : TwistedSmProj k),
      R.coev A =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.unit, TwistedSmProj.prod, TwistedSmProj.dual])
          (rationalChowGroupLinearEquivOfIso
            (AlgebraicGeometry.SmProj.schemeIsoOfIso
              (AlgebraicGeometry.SmProj.specProdIso (A.variety.prod A.variety))).symm
            (A.variety.dim : ℤ) (transposeGraphRationalClass (𝟙 A.variety) 0))
  /-- `R.ev A` is the diagonal class `[Δ_X]_ℚ` transported to `(X ×_k X) ×_k Spec k`. -/
  ev_eq :
    ∀ (A : TwistedSmProj k),
      R.ev A =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.unit, TwistedSmProj.prod, TwistedSmProj.dual])
          (rationalChowGroupLinearEquivOfIso
            (AlgebraicGeometry.SmProj.schemeIsoOfIso
              (AlgebraicGeometry.SmProj.prodSpecIso (A.variety.prod A.variety))).symm
            (A.variety.dim : ℤ) (transposeGraphRationalClass (𝟙 A.variety) 0))
  /-- Exterior tensor product of transpose graphs equals the transpose graph of `SmProj.prodMap`. -/
  tensorCorr_graphMap :
    ∀ {X₁ Y₁ X₂ Y₂ : AlgebraicGeometry.SmProj k} (f : Y₁ ⟶ X₁) (g : Y₂ ⟶ X₂) (m₁ m₂ : ℤ),
      R.tensorCorr ⟨X₁, m₁⟩ ⟨Y₁, m₁⟩ ⟨X₂, m₂⟩ ⟨Y₂, m₂⟩
          (R.graphMap f m₁) (R.graphMap g m₂) =
        R.graphMap (SmProj.prodMap f g) (m₁ + m₂)
  /-- Pullback of the fundamental class along any morphism `f : Y ⟶ X` is `[Y]_ℚ`. -/
  comp_fundamental_graphMap :
    ∀ {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X),
      R.comp (TwistedSmProj.unit k) ⟨X, 0⟩ ⟨Y, 0⟩
          (AlgebraicGeometry.Chow.rationalChowGroupCongr
            (by simp [TwistedSmProj.unit])
            (rationalChowGroupLinearEquivOfIso
              (AlgebraicGeometry.SmProj.schemeIsoOfIso
                (AlgebraicGeometry.SmProj.specProdIso X)).symm
              (X.dim : ℤ) (SmProj.fundamentalRationalChow X)))
          (R.graphMap f 0) =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp [TwistedSmProj.unit])
          (rationalChowGroupLinearEquivOfIso
            (AlgebraicGeometry.SmProj.schemeIsoOfIso
              (AlgebraicGeometry.SmProj.specProdIso Y)).symm
            (Y.dim : ℤ) (SmProj.fundamentalRationalChow Y))
  /-- Composition with `R.graphMap f 0` along flat `f : Y ⟶ X` of pure relative dimension `d`
  computes `Chow.rationalFlatPullback`. -/
  comp_flatPullback :
    ∀ {X Y : AlgebraicGeometry.SmProj k} (d : ℕ) (f : Y ⟶ X)
      [Flat f.hom] [TauCeti.AlgebraicGeometry.PureRelativeDimension d f.hom]
      (_ : Y.dim = X.dim + d) (s : ℤ) (c : rationalChowGroup X.scheme s),
      have _ := SmProj.locallyOfFiniteType_hom f
      R.comp ⟨AlgebraicGeometry.SmProj.spec k, s - X.dim⟩ ⟨X, 0⟩ ⟨Y, 0⟩
          (AlgebraicGeometry.Chow.rationalChowGroupCongr
            (by simp)
            (rationalChowGroupLinearEquivOfIso
              (AlgebraicGeometry.SmProj.schemeIsoOfIso
                (AlgebraicGeometry.SmProj.specProdIso X)).symm s c))
          (R.graphMap f 0) =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp; omega)
          (rationalChowGroupLinearEquivOfIso
            (AlgebraicGeometry.SmProj.schemeIsoOfIso
              (AlgebraicGeometry.SmProj.specProdIso Y)).symm
            (s + d) (AlgebraicGeometry.Chow.rationalFlatPullback k d f.hom c))
  /-- Composition with `[Γ_g]_ℚ` along any `g : X ⟶ Y` computes `Chow.rationalProperPushforward`. -/
  comp_properPushforward :
    ∀ {X Y : AlgebraicGeometry.SmProj k} (g : X ⟶ Y) (s : ℤ) (c : rationalChowGroup X.scheme s),
      have _ := SmProj.isProper_hom g
      R.comp ⟨AlgebraicGeometry.SmProj.spec k, s - X.dim⟩ ⟨X, 0⟩ ⟨Y, (Y.dim : ℤ) - X.dim⟩
          (AlgebraicGeometry.Chow.rationalChowGroupCongr
            (by simp)
            (rationalChowGroupLinearEquivOfIso
              (AlgebraicGeometry.SmProj.schemeIsoOfIso
                (AlgebraicGeometry.SmProj.specProdIso X)).symm s c))
          (covariantGraphRationalClass g 0 ((Y.dim : ℤ) - X.dim) (by omega)) =
        AlgebraicGeometry.Chow.rationalChowGroupCongr
          (by simp)
          (rationalChowGroupLinearEquivOfIso
            (AlgebraicGeometry.SmProj.schemeIsoOfIso
              (AlgebraicGeometry.SmProj.specProdIso Y)).symm
            s (AlgebraicGeometry.Chow.rationalProperPushforward k g.hom c))
  /-- Composition of covariant graphs `[Γ_{g₁}]_ℚ` and `[Γ_{g₂}]_ℚ` equals `[Γ_{g₁ ≫ g₂}]_ℚ`. -/
  comp_covariantGraph :
    ∀ {X Y Z : AlgebraicGeometry.SmProj k} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z),
      R.comp ⟨X, 0⟩ ⟨Y, (Y.dim : ℤ) - X.dim⟩ ⟨Z, (Z.dim : ℤ) - X.dim⟩
          (covariantGraphRationalClass g₁ 0 ((Y.dim : ℤ) - X.dim) (by omega))
          (covariantGraphRationalClass g₂ ((Y.dim : ℤ) - X.dim) ((Z.dim : ℤ) - X.dim) (by omega)) =
        covariantGraphRationalClass (g₁ ≫ g₂) 0 ((Z.dim : ℤ) - X.dim) (by omega)
  /-- Pairing `[Y]_ℚ = R.graphMap (toSpec Y) 0` with a zero-cycle correspondence `β` computes
  `Chow.rationalChowDegree`. -/
  comp_chowDegree :
    ∀ (Y : AlgebraicGeometry.SmProj k) (β : TwistedSmProj.Corr ⟨Y, 0⟩ (TwistedSmProj.unit k)),
      rationalChowGroupUniqueZeroEquiv
          ((AlgebraicGeometry.SmProj.spec k).prod (AlgebraicGeometry.SmProj.spec k)).scheme
          (R.comp (TwistedSmProj.unit k) ⟨Y, 0⟩ (TwistedSmProj.unit k)
            (R.graphMap (AlgebraicGeometry.SmProj.toSpec Y) 0) β) =
        AlgebraicGeometry.Chow.rationalChowDegree k Y.scheme
          (AlgebraicGeometry.Chow.rationalChowGroupCongr
            (by simp)
            (rationalChowGroupLinearEquivOfIso
              (AlgebraicGeometry.SmProj.schemeIsoOfIso
                (AlgebraicGeometry.SmProj.prodSpecIso Y)) 0 β))

section FultonSpec

variable {k : Type u} [Field k]

/-- Under `IsFultonCorrespondenceRing k R`, `R.idCorr ⟨X, m⟩` equals the diagonal class
`transposeGraphRationalClass (𝟙 X) m`. -/
theorem IsFultonCorrespondenceRing.idCorr_eq {R : ChowCorrespondenceRing k}
    (hR : IsFultonCorrespondenceRing k R) (X : AlgebraicGeometry.SmProj k) (m : ℤ) :
    R.idCorr ⟨X, m⟩ = transposeGraphRationalClass (𝟙 X) m := by
  rw [← R.graphMap_id X m, hR.graphMap_eq]

/-- Under `IsFultonCorrespondenceRing k R`, for every nonempty integral `Y : SmProj k` and
`f : Y ⟶ X`, `R.graphMap f m` is nonzero (rejecting zeroed graph maps). -/
theorem IsFultonCorrespondenceRing.graphMap_ne_zero {R : ChowCorrespondenceRing k}
    (hR : IsFultonCorrespondenceRing k R) {X Y : AlgebraicGeometry.SmProj k}
    [Nonempty Y.scheme] [IsIntegral Y.scheme] (f : Y ⟶ X) (m : ℤ) :
    R.graphMap f m ≠ 0 := by
  rw [hR.graphMap_eq]
  exact transposeGraphRationalClass_ne_zero f m

/-- Under `IsFultonCorrespondenceRing k R`, for every nonempty integral `Y : SmProj k`,
`R.graphMap (toSpec Y) 0` is nonzero (rejecting zeroed `toSpec` correspondences). -/
theorem IsFultonCorrespondenceRing.graphMap_toSpec_ne_zero {R : ChowCorrespondenceRing k}
    (hR : IsFultonCorrespondenceRing k R) (Y : AlgebraicGeometry.SmProj k)
    [Nonempty Y.scheme] [IsIntegral Y.scheme] :
    R.graphMap (AlgebraicGeometry.SmProj.toSpec Y) 0 ≠ 0 :=
  hR.graphMap_ne_zero (AlgebraicGeometry.SmProj.toSpec Y) 0

/-- Under `IsFultonCorrespondenceRing k R`, for every nonempty integral `Y : SmProj k` and
`f : Y ⟶ X`, `R.graphMap f m ≠ (2 : ℚ) • transposeGraphRationalClass f m` (rejecting rescaled
correspondence rings). -/
theorem IsFultonCorrespondenceRing.graphMap_ne_two_smul {R : ChowCorrespondenceRing k}
    (hR : IsFultonCorrespondenceRing k R) {X Y : AlgebraicGeometry.SmProj k}
    [Nonempty Y.scheme] [IsIntegral Y.scheme] (f : Y ⟶ X) (m : ℤ) :
    R.graphMap f m ≠ (2 : ℚ) • transposeGraphRationalClass f m := fun heq ↦ by
  rw [hR.graphMap_eq] at heq
  have hzero : transposeGraphRationalClass f m = 0 := by
    calc transposeGraphRationalClass f m
      _ = (2 : ℚ) • transposeGraphRationalClass f m - transposeGraphRationalClass f m := by
        rw [two_smul, add_sub_cancel_right]
      _ = transposeGraphRationalClass f m - transposeGraphRationalClass f m := by rw [← heq]
      _ = 0 := sub_self _
  exact transposeGraphRationalClass_ne_zero f m hzero

/-- Under `IsFultonCorrespondenceRing k R`, `R.graphMap (toSpec Y) 0` cannot be rescaled by `2`. -/
theorem IsFultonCorrespondenceRing.graphMap_toSpec_ne_two_smul {R : ChowCorrespondenceRing k}
    (hR : IsFultonCorrespondenceRing k R) (Y : AlgebraicGeometry.SmProj k)
    [Nonempty Y.scheme] [IsIntegral Y.scheme] :
    R.graphMap (AlgebraicGeometry.SmProj.toSpec Y) 0 ≠
      (2 : ℚ) • transposeGraphRationalClass (AlgebraicGeometry.SmProj.toSpec Y) 0 :=
  hR.graphMap_ne_two_smul (AlgebraicGeometry.SmProj.toSpec Y) 0

/-- Under `IsFultonCorrespondenceRing k R`, for every nonempty integral `X : SmProj k`,
`R.idCorr ⟨X, m⟩ ≠ 0`. -/
theorem IsFultonCorrespondenceRing.idCorr_ne_zero {R : ChowCorrespondenceRing k}
    (hR : IsFultonCorrespondenceRing k R) (X : AlgebraicGeometry.SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] (m : ℤ) :
    R.idCorr ⟨X, m⟩ ≠ 0 := by
  rw [hR.idCorr_eq]
  exact transposeGraphRationalClass_ne_zero (𝟙 X) m

end FultonSpec

/-! ### 2. Base-Case, Non-Vacuity Witnesses, and Hypothesis-Sharpness Theorems -/

/-- **Base case (under standard Lean axioms) (`dim = 0`, `Spec k`)**: for every
`R : ChowCorrespondenceRing k` over any field `k`, the Chow motive `motiveOf R (SmProj.spec k)` is
nonzero, of abelian type, and Kimura finite-dimensional. -/
theorem motiveOf_spec_abelianType_and_kimuraFiniteDim {k : Type u} [Field k]
    (R : ChowCorrespondenceRing k) :
    ¬ IsZero (motiveOf R (AlgebraicGeometry.SmProj.spec k)) ∧
      TauCeti.IsAbelianTypeMotive (curveChowMotivesOf R) (tateLineBundleOf R)
        (motiveOf R (AlgebraicGeometry.SmProj.spec k)) ∧
      TauCeti.IsKimuraFiniteDim (motiveOf R (AlgebraicGeometry.SmProj.spec k)) := by
  refine ⟨fun h0 ↦ ?_,
    TauCeti.IsAbelianTypeMotive.tensorUnit.of_iso ⟨(motiveSpecIso R).symm⟩,
    TauCeti.isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim.of_iso (motiveSpecIso R).symm⟩
  have hU : IsZero (𝟙_ (ChowMotivesOf R)) := h0.of_iso (motiveSpecIso R).symm
  have h10 : (1 : End (𝟙_ (ChowMotivesOf R))) = 0 := End.ext (hU.eq_of_src _ _)
  have hrat := congrArg (endTensorUnitRingEquiv R) h10
  rw [map_one, map_zero] at hrat
  exact one_ne_zero hrat

/-- **Sharpness (under standard Lean axioms) of `g₁ ≠ 0, g₂ ≠ 0` at degree `d = 1` in Katsura–Shioda
dominance**: over any field `k`, at `d = 1`, `m₁ = m₂ = 2`, the degenerate linear pair `g₁ = X 0`,
`g₂ = 0` has homogeneous summands of degree `1` and smooth split sum
`splitHypersurfaceFinPoly g₁ g₂`, yet `g₂` is **not** a smooth hypersurface form (its locus is all
of `ℙ¹_k`, of codimension `0` rather than `1`). -/
theorem shioda_split_degree_one_zero_summand_counterexample (k : Type u) [Field k] :
    ∃ (g₁ g₂ : MvPolynomial (Fin 2) k),
      g₁.IsHomogeneous 1 ∧ g₂.IsHomogeneous 1 ∧
      IsSmoothHypersurfaceForm 1 (splitHypersurfaceFinPoly g₁ g₂) ∧
      ¬ IsSmoothHypersurfaceForm 1 g₂ := by
  refine ⟨X 0, 0, isHomogeneous_X k 0, isHomogeneous_zero (Fin 2) k 1,
    isSmoothHypersurfaceForm_iff.mpr
      ⟨isHomogeneous_splitHypersurfaceFinPoly (isHomogeneous_X k 0)
        (isHomogeneous_zero (Fin 2) k 1), fun _ _ _ ↦ ⟨Fin.castAdd 2 0, ?_⟩⟩,
    fun hsm ↦ hsm.ne_zero rfl⟩
  rw [pderiv_splitHypersurfaceFinPoly_castAdd]
  simp

/-- **Sharpness (under standard Lean axioms) of odd dimension in odd-hypersurface symmetrizer
vanishing**: for every `R : ChowCorrespondenceRing k` over any field `k`, the `0`-dimensional
(even-dimensional) smooth projective scheme `SmProj.spec k` admits **no** positive `m` whose
symmetrizer on `motiveOf R (SmProj.spec k)` lies in
`PaperLib.CategoryTheory.negligibleIdeal`. -/
theorem even_dim_spec_not_hasOddHypersurfaceSymmetrizer {k : Type u} [Field k]
    (R : ChowCorrespondenceRing k) :
    (AlgebraicGeometry.SmProj.spec k).dim = 0 ∧
      ¬ ∃ m : ℕ, 0 < m ∧
        TauCeti.symmetrizer (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m ∈
          (PaperLib.CategoryTheory.negligibleIdeal (ChowMotivesOf R)).hom
            (TauCeti.tensorPow (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m)
            (TauCeti.tensorPow (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m) :=
  ⟨rfl, fun ⟨m, _, hm⟩ ↦ not_symmetrizer_mem_negligibleIdeal_motiveOf_spec R m hm⟩

/-- Membership characterization of `curveChowMotivesOf R` (standard Lean axioms only). -/
theorem mem_curveChowMotivesOf_iff {k : Type u} [Field k] (R : ChowCorrespondenceRing k)
    {M : ChowMotivesOf R} :
    M ∈ curveChowMotivesOf R ↔
      ∃ C : AlgebraicGeometry.SmProj k, C.dim = 1 ∧ M = motiveOf R C :=
  Iff.rfl

-- Geometric nonvanishing & anti-degeneracy witness (standard Lean axioms) on a smooth plane conic
-- over any algebraically closed characteristic-zero field `k`.
example (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    let hC : IsSmoothHypersurfaceForm 2 (fermatPoly (R := k) 2 3) :=
      isSmoothHypersurfaceForm_fermatPoly (by norm_num : ((2 : ℕ) : k) ≠ 0)
    let C := AlgebraicGeometry.SmProj.hypersurface hC
    SmProj.fundamentalRationalChow C ≠ 0 ∧
      transposeGraphRationalClass (AlgebraicGeometry.SmProj.toSpec C) 0 ≠ 0 ∧
      transposeGraphRationalClass (𝟙 C) 0 ≠ 0 ∧
      (∀ R : ChowCorrespondenceRing k, IsFultonCorrespondenceRing k R →
        R.graphMap (AlgebraicGeometry.SmProj.toSpec C) 0 ≠ 0 ∧
          R.graphMap (𝟙 C) 0 ≠ (2 : ℚ) • transposeGraphRationalClass (𝟙 C) 0) := by
  intro hC C
  have _ : Nonempty C.scheme := AlgebraicGeometry.SmProj.nonempty_hypersurface hC (by decide)
  have _ : IsIntegral C.scheme :=
    AlgebraicGeometry.SmProj.isIntegral_hypersurface hC (by decide) (by decide)
  exact ⟨SmProj.fundamentalRationalChow_ne_zero C,
    transposeGraphRationalClass_ne_zero (AlgebraicGeometry.SmProj.toSpec C) 0,
    transposeGraphRationalClass_ne_zero (𝟙 C) 0,
    fun R hR ↦ ⟨hR.graphMap_toSpec_ne_zero C, hR.graphMap_ne_two_smul (𝟙 C) 0⟩⟩

-- Joint-hypothesis non-vacuity witness (standard Lean axioms) for the Katsura–Shioda split
-- hypersurface clause at `d = 3`, `m₁ = m₂ = 2` (Fermat cubic surface in `ℙ³_k`).
example (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (g₁ g₂ : MvPolynomial (Fin 2) k)
      (hs₁ : IsSmoothHypersurfaceForm 3 g₁) (hs₂ : IsSmoothHypersurfaceForm 3 g₂)
      (hcone₁ : IsSmoothHypersurfaceForm 3 (fermatConeFinPoly 3 g₁))
      (hcone₂ : IsSmoothHypersurfaceForm 3 (fermatConeFinPoly 3 g₂))
      (hsplit : IsSmoothHypersurfaceForm 3 (splitHypersurfaceFinPoly g₁ g₂)),
      Nonempty (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 2) hs₁).scheme ∧
      Nonempty (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 2) hs₂).scheme ∧
      Nonempty (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 3) hcone₁).scheme ∧
      Nonempty (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 3) hcone₂).scheme ∧
      Nonempty (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 4) hsplit).scheme ∧
      IsIntegral
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 4) hsplit).scheme := by
  have hd3 : ((3 : ℕ) : k) ≠ 0 := by norm_num
  have hs : IsSmoothHypersurfaceForm 3 (fermatPoly (R := k) 3 2) :=
    isSmoothHypersurfaceForm_fermatPoly hd3
  have hcone : IsSmoothHypersurfaceForm 3 (fermatConeFinPoly 3 (fermatPoly (R := k) 3 2)) :=
    isSmoothHypersurfaceForm_fermatConeFinPoly hd3 hs
  have hsplit : IsSmoothHypersurfaceForm 3
      (splitHypersurfaceFinPoly (fermatPoly (R := k) 3 2) (fermatPoly (R := k) 3 2)) :=
    (isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff (by decide : 2 ≤ 3) hd3
      hs.isHomogeneous hs.isHomogeneous).mpr ⟨hs, hs⟩
  refine ⟨fermatPoly 3 2, fermatPoly 3 2, hs, hs, hcone, hcone, hsplit,
    AlgebraicGeometry.SmProj.nonempty_hypersurfaceOfGeTwo _ hs (by decide),
    AlgebraicGeometry.SmProj.nonempty_hypersurfaceOfGeTwo _ hs (by decide),
    AlgebraicGeometry.SmProj.nonempty_hypersurfaceOfGeTwo _ hcone (by decide),
    AlgebraicGeometry.SmProj.nonempty_hypersurfaceOfGeTwo _ hcone (by decide),
    AlgebraicGeometry.SmProj.nonempty_hypersurfaceOfGeTwo _ hsplit (by decide),
    AlgebraicGeometry.SmProj.isIntegral_hypersurfaceOfGeTwo _ (by decide) hsplit (by decide)⟩

-- Joint-hypothesis non-vacuity witness (standard Lean axioms) for the cyclic quartic K3 surface
-- and odd-dimensional hypersurface Chow–Künneth clauses (Fermat quartic K3 in `ℙ³_k` and Fermat
-- cubic threefold in `ℙ⁴_k`).
example (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∃ (f : MvPolynomial (Fin 3) k)
      (_hf : IsSmoothHypersurfaceForm 4 f)
      (hcone : IsSmoothHypersurfaceForm 4 (fermatConeFinPoly 4 f)),
      (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 4) hcone).dim = 2 ∧
      Nonempty (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 4) hcone).scheme ∧
      IsIntegral (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (by decide : 2 ≤ 4) hcone).scheme) ∧
    (∃ (G : MvPolynomial (Fin (3 + 2)) k) (hG : IsSmoothHypersurfaceForm 3 G),
      Odd 3 ∧ 0 < 3 ∧ (AlgebraicGeometry.SmProj.hypersurface hG).dim = 3 ∧
      Nonempty (AlgebraicGeometry.SmProj.hypersurface hG).scheme ∧
      IsIntegral (AlgebraicGeometry.SmProj.hypersurface hG).scheme) := by
  have hd4 : ((4 : ℕ) : k) ≠ 0 := by norm_num
  have hd3 : ((3 : ℕ) : k) ≠ 0 := by norm_num
  have hf : IsSmoothHypersurfaceForm 4 (fermatPoly (R := k) 4 3) :=
    isSmoothHypersurfaceForm_fermatPoly hd4
  have hcone : IsSmoothHypersurfaceForm 4 (fermatConeFinPoly 4 (fermatPoly (R := k) 4 3)) :=
    isSmoothHypersurfaceForm_fermatConeFinPoly hd4 hf
  have hG : IsSmoothHypersurfaceForm 3 (fermatPoly (R := k) 3 5) :=
    isSmoothHypersurfaceForm_fermatPoly hd3
  refine ⟨⟨fermatPoly 4 3, hf, hcone,
      AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo_dim (by decide : 2 ≤ 4) hcone,
      AlgebraicGeometry.SmProj.nonempty_hypersurfaceOfGeTwo (by decide : 2 ≤ 4) hcone (by decide),
      AlgebraicGeometry.SmProj.isIntegral_hypersurfaceOfGeTwo
        (by decide : 2 ≤ 4) (by decide) hcone (by decide)⟩,
    ⟨fermatPoly 3 5, hG, ⟨1, rfl⟩, by decide, AlgebraicGeometry.SmProj.hypersurface_dim hG,
      AlgebraicGeometry.SmProj.nonempty_hypersurface hG (by decide),
      AlgebraicGeometry.SmProj.isIntegral_hypersurface hG (by decide) (by decide)⟩⟩

-- Concrete base-field non-vacuity witness over `ℂ` confirming `[Field ℂ] [IsAlgClosed ℂ]
-- [CharZero ℂ]` together with smooth Fermat quartic K3 and cubic threefold equations.
example :
    IsSmoothHypersurfaceForm 4 (fermatConeFinPoly 4 (fermatPoly (R := ℂ) 4 3)) ∧
    IsSmoothHypersurfaceForm 3 (fermatPoly (R := ℂ) 3 5) := by
  have hd4 : ((4 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hd3 : ((3 : ℕ) : ℂ) ≠ 0 := by norm_num
  exact ⟨isSmoothHypersurfaceForm_fermatConeFinPoly hd4 (isSmoothHypersurfaceForm_fermatPoly hd4),
    isSmoothHypersurfaceForm_fermatPoly hd3⟩

/-! ### 3. Canonical Fulton–Kimura–Katsura–Shioda–K3–Lefschetz Megatheorem -/

/-- **Canonical Fulton–Manin–Kimura–Katsura–Shioda–van Geemen–Lefschetz pillar for Chow motives**:
over any field `k : Type u`, rational Chow groups on smooth projective `k`-schemes carry Fulton's
refined intersection correspondence ring `R : ChowCorrespondenceRing k` satisfying
`IsFultonCorrespondenceRing k R` (W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998,
Ch. 8 & §16.1, `doi:10.1007/978-1-4612-1700-8`; Yu. I. Manin, *Correspondences, motifs and
monoidal transformations*, Mat. Sb. **77**(119) (1968), 475–507,
`doi:10.1070/SM1968v006n04ABEH001070`; A. J. Scholl, *Classical motives*, Proc. Sympos. Pure Math.
**55**, Part 1 (1994), 163–187, `doi:10.1090/pspum/055.1/1265529`) such that on `ChowMotivesOf R`:
1. Over algebraically closed `k`, every `0`-dimensional `Z : SmProj k` has Chow motive isomorphic
   to a finite biproduct of `𝟙_ (ChowMotivesOf R)`, and over any field `k`, every `1`-dimensional
   `C : SmProj k` has Kimura finite-dimensional Chow motive (S.-I. Kimura, *Chow groups are finite
   dimensional, in some sense*, Math. Ann. **331** (2005), no. 1, 173–201, Cor. 4.2, Cor. 4.4 &
   Prop. 6.6, `doi:10.1007/s00208-004-0577-3`).
2. Over algebraically closed characteristic-zero `k`, for `1 ≤ d`, `2 ≤ m₁`, `2 ≤ m₂` and smooth
   degree-`d` hypersurfaces `W₁ = V_+(g₁)`, `W₂ = V_+(g₂)`, Fermat cones `Z₁, Z₂`, and split
   hypersurface `Z = V_+(g₁ + g₂)`, blowing up `Z₁ ×_k Z₂` along `W₁ ×_k W₂` resolves the
   Katsura–Shioda map into a dominant morphism `φ : Ytilde ⟶ Z` satisfying Manin's codimension-`2`
   blowup formula (with `pPush = π_*` given by `covariantGraphRationalClass π 0 0`) and splitting
   `h(Z)` off `h(Ytilde)` (T. Shioda and T. Katsura, *On Fermat varieties*, Tohoku Math. J. (2)
   **31** (1979), no. 1, 97–115, Rem. 1.10, `doi:10.2748/tmj/1178229881`; Manin 1968, §9;
   Fulton 1998, Prop. 6.7(e) & §16.1).
3. Over algebraically closed characteristic-zero `k`, every smooth cyclic quartic K3 surface
   `V_+(f(x₀, x₁, x₂) + x₃⁴) ⊂ ℙ³_k` has Chow motive of abelian type (B. van Geemen, *Kuga–Satake
   varieties and the Hodge conjecture*, NATO Sci. Ser. C **548** (2000), 51–82, Ex. 11.3,
   `doi:10.1007/978-94-011-4098-0_3`; U. Schlickewei, *The Hodge conjecture for self-products of
   certain K3 surfaces*, J. Algebra **324** (2010), no. 3, 507–529, Thm. 2,
   `doi:10.1016/j.jalgebra.2010.04.017`; C. Pedrini, *On the finite dimensionality of a K3
   surface*, Manuscripta Math. **138** (2012), 59–72, Prop. 5.3,
   `doi:10.1007/s00229-011-0483-4`; R. Laterveer, *A family of K3 surfaces having
   finite-dimensional motive*, Arch. Math. (Basel) **106** (2016), no. 6, 515–524, Thm. 2,
   `doi:10.1007/s00013-016-0899-x`).
4. Over algebraically closed characteristic-zero `k`, every smooth projective hypersurface of odd
   dimension `n` and positive degree `d > 0` admits an odd-hypersurface Chow–Künneth decomposition
   (S. L. Kleiman, *Algebraic cycles and the Weil conjectures*, Dix Exposés sur la Cohomologie des
   Schémas, North-Holland, 1968, 359–386; Scholl 1994, §4.1; J. P. Murre, J. Nagel, and C. A. M.
   Peters, *Lectures on the Theory of Pure Motives*, AMS Univ. Lecture Ser. **61**, 2013,
   Prop. 2.2.1 & Ch. 7, `doi:10.1090/ulect/061`). -/
megatheorem fulton_chowMotive_and_hypersurface_pillars (k : Type u) [Field k] :
    ∃ R : ChowCorrespondenceRing k,
      IsFultonCorrespondenceRing k R ∧
      (∀ [IsAlgClosed k] (Z : AlgebraicGeometry.SmProj k), Z.dim = 0 →
        ∃ r : ℕ, Nonempty (motiveOf R Z ≅ ⨁ fun _ : Fin r ↦ 𝟙_ (ChowMotivesOf R))) ∧
      (∀ (C : AlgebraicGeometry.SmProj k), C.dim = 1 →
        TauCeti.IsKimuraFiniteDim (motiveOf R C)) ∧
      (∀ [IsAlgClosed k] [CharZero k] {d m₁ m₂ : ℕ}, 1 ≤ d → ∀ (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
        {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
        (hs₁ : IsSmoothHypersurfaceForm d g₁) (hs₂ : IsSmoothHypersurfaceForm d g₂)
        (hcone₁ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₁))
        (hcone₂ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₂))
        (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)),
        let W := (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs₁).prod
          (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs₂)
        let Z₁₂ :=
          (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hcone₁).prod
          (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂) hcone₂)
        let Z := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hsplit
        let E := (tateLineBundleOf R).twistObj (motiveOf R W) (-1)
        ∃ (Ytilde : AlgebraicGeometry.SmProj k) (hY : Ytilde.dim = m₁ + m₂ - 2)
          (π : Ytilde ⟶ Z₁₂) (φ : Ytilde ⟶ Z)
          (pPush : motiveOf R Ytilde ⟶ motiveOf R Z₁₂)
          (excPush : Fin (2 - 1) → (E ⟶ motiveOf R Ytilde))
          (excPull : Fin (2 - 1) → (motiveOf R Ytilde ⟶ E)),
          pPush = (embedPre R).map
            (covariantGraphRationalClass π 0 0 (by simp [Z₁₂, hY]; omega)) ∧
          IsMotivicBlowupDecomp ((chowMotiveFunctorOf R).map π.op) pPush excPush excPull ∧
          ∃ r : Retract (motiveOf R Z) (motiveOf R Ytilde),
            r.i = (chowMotiveFunctorOf R).map φ.op) ∧
      (∀ [IsAlgClosed k] [CharZero k] {f : MvPolynomial (Fin 3) k},
        IsSmoothHypersurfaceForm 4 f → ∀ (h4 : 2 ≤ 4)
        (hcone : IsSmoothHypersurfaceForm 4 (fermatConeFinPoly 4 f)),
        TauCeti.IsAbelianTypeMotive (curveChowMotivesOf R) (tateLineBundleOf R)
          (motiveOf R (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo h4 hcone))) ∧
      (∀ [IsAlgClosed k] [CharZero k] {n d : ℕ}, Odd n → 0 < d →
        ∀ {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G),
        HasOddHypersurfaceChowKunneth (tateLineBundleOf R)
          (motiveOf R (AlgebraicGeometry.SmProj.hypersurface hG)))

/-! ### 4. Canonical `ChowMotives k` Interfaces -/

/-- Canonical `ChowCorrespondenceRing k` over a field `k` chosen from
`fulton_chowMotive_and_hypersurface_pillars`. -/
@[megatheorem_corollary]
noncomputable def fultonCorrespondenceRing (k : Type u) [Field k] : ChowCorrespondenceRing k :=
  (fulton_chowMotive_and_hypersurface_pillars k).choose

/-- `fultonCorrespondenceRing k` satisfies `IsFultonCorrespondenceRing k` (pinning its
correspondence operations to Fulton's intersection-theoretic graphs and Chow operations). -/
@[megatheorem_corollary]
theorem fultonCorrespondenceRing_isFulton (k : Type u) [Field k] :
    IsFultonCorrespondenceRing k (fultonCorrespondenceRing k) :=
  (fulton_chowMotive_and_hypersurface_pillars k).choose_spec.1

/-- Nonemptiness of `ChowCorrespondenceRing k` over any field `k`. -/
@[megatheorem_corollary]
theorem fulton_manin_chow_correspondence_ring (k : Type u) [Field k] :
    Nonempty (ChowCorrespondenceRing k) :=
  ⟨fultonCorrespondenceRing k⟩

/-- **Grothendieck's category of pure rational Chow motives** $\mathcal{M}_{\mathrm{rat}}(k)$ over a
field `k`, equipped automatically with `Category.{u}`, `Preadditive`, `Linear ℚ`, `HasZeroObject`,
`HasBinaryBiproducts`, `HasFiniteBiproducts`, `IsIdempotentComplete`, `MonoidalCategory`,
`MonoidalPreadditive`, `MonoidalLinear ℚ`, `BraidedCategory`, `SymmetricCategory`, and
`RigidCategory`. -/
@[megatheorem_corollary]
noncomputable abbrev ChowMotives (k : Type u) [Field k] : Type (u + 1) :=
  ChowMotivesOf (fultonCorrespondenceRing k)

/-- Contravariant Chow motive functor $h : (\mathrm{SmProj}_k)^{\mathrm{op}} \to
\mathcal{M}_{\mathrm{rat}}(k)$ sending `X` to $h(X)$ and `f : Y ⟶ X` to $[Γ_f^t]_{\mathbb{Q}}$. -/
@[expose, megatheorem_corollary]
noncomputable def chowMotiveFunctor (k : Type u) [Field k] :
    (AlgebraicGeometry.SmProj k)ᵒᵖ ⥤ ChowMotives k :=
  chowMotiveFunctorOf (fultonCorrespondenceRing k)

/-- The pure rational Chow motive $h(X) \in \mathcal{M}_{\mathrm{rat}}(k)$ of a smooth projective
`k`-scheme `X : SmProj k`. -/
@[megatheorem_corollary]
noncomputable abbrev SmProj.chowMotive {k : Type u} [Field k]
    (X : AlgebraicGeometry.SmProj k) : ChowMotives k :=
  motiveOf (fultonCorrespondenceRing k) X

/-- Functorial isomorphism `SmProj.chowMotive X ≅ SmProj.chowMotive Y` in `ChowMotives k` induced
by an isomorphism `e : X ≅ Y` in `SmProj k`. -/
@[expose, megatheorem_corollary]
noncomputable def SmProj.chowMotiveIsoOfIso {k : Type u} [Field k]
    {X Y : AlgebraicGeometry.SmProj k} (e : X ≅ Y) :
    SmProj.chowMotive X ≅ SmProj.chowMotive Y :=
  (chowMotiveFunctor k).mapIso e.op.symm

/-- `SmProj.chowMotiveIsoOfIso` sends `Iso.refl X` to `Iso.refl (SmProj.chowMotive X)`. -/
@[megatheorem_corollary, simp]
theorem SmProj.chowMotiveIsoOfIso_refl {k : Type u} [Field k] (X : AlgebraicGeometry.SmProj k) :
    SmProj.chowMotiveIsoOfIso (Iso.refl X) = Iso.refl (SmProj.chowMotive X) :=
  Iso.ext ((chowMotiveFunctor k).map_id (.op X))

/-- Canonical isomorphism `h(Spec k) ≅ 𝟙_ (ChowMotives k)`. -/
@[expose, megatheorem_corollary]
noncomputable def SmProj.chowMotiveSpecIso (k : Type u) [Field k] :
    SmProj.chowMotive (AlgebraicGeometry.SmProj.spec k) ≅ 𝟙_ (ChowMotives k) :=
  motiveSpecIso (fultonCorrespondenceRing k)

/-- Multiplicativity isomorphism `h(X ×_k Y) ≅ h(X) ⊗ h(Y)` in `ChowMotives k`. -/
@[expose, megatheorem_corollary]
noncomputable def SmProj.chowMotiveProdIso {k : Type u} [Field k]
    (X Y : AlgebraicGeometry.SmProj k) :
    SmProj.chowMotive (X.prod Y) ≅ SmProj.chowMotive X ⊗ SmProj.chowMotive Y :=
  motiveProdIso (fultonCorrespondenceRing k) X Y

/-- Canonical `TateLineBundle` on `ChowMotives k`, with `line m = (Spec k, m)` and Lefschetz motive
`𝕃 = line (-1)`. -/
@[expose, megatheorem_corollary]
noncomputable def chowTateLineBundle (k : Type u) [Field k] : TateLineBundle (ChowMotives k) :=
  tateLineBundleOf (fultonCorrespondenceRing k)

/-- Generating set of Chow motives of `1`-dimensional smooth projective `k`-schemes in
`ChowMotives k`. -/
@[expose, megatheorem_corollary]
noncomputable def curveChowMotives (k : Type u) [Field k] : Set (ChowMotives k) :=
  curveChowMotivesOf (fultonCorrespondenceRing k)

/-- Membership characterization of `curveChowMotives k`. -/
@[megatheorem_corollary]
theorem mem_curveChowMotives_iff {k : Type u} [Field k] {M : ChowMotives k} :
    M ∈ curveChowMotives k ↔
      ∃ C : AlgebraicGeometry.SmProj k, C.dim = 1 ∧ M = SmProj.chowMotive C :=
  Iff.rfl

/-- **Canonical `ℚ`-linear identification of motivic Chow groups with geometric rational Chow
groups**: `((chowTateLineBundle k).line (-r) ⟶ SmProj.chowMotive X) ≃ₗ[ℚ]
CH_{X.dim - r}(X)_ℚ = CH^r(X)_ℚ` for every `X : SmProj k` and `r : ℤ`. -/
@[expose, megatheorem_corollary]
noncomputable def SmProj.chowCycleLinearEquiv {k : Type u} [Field k]
    (X : AlgebraicGeometry.SmProj k) (r : ℤ) :
    ((chowTateLineBundle k).line (-r) ⟶ SmProj.chowMotive X) ≃ₗ[ℚ]
      rationalChowGroup X.scheme ((X.dim : ℤ) - r) :=
  motiveChowCycleLinearEquiv (fultonCorrespondenceRing k) X r

/-- Canonical ring isomorphism `End (𝟙_ (ChowMotives k)) ≃+* ℚ`. -/
@[expose, megatheorem_corollary]
noncomputable def endTensorUnitChowMotivesRingEquiv (k : Type u) [Field k] :
    End (𝟙_ (ChowMotives k)) ≃+* ℚ :=
  endTensorUnitRingEquiv (fultonCorrespondenceRing k)

/-- All morphisms between Tate lines in `ChowMotives k` have trivial intersection with
`PaperLib.CategoryTheory.negligibleIdeal`. -/
@[megatheorem_corollary]
theorem negligibleIdeal_hom_chowTateLine_eq_bot (k : Type u) [Field k] (r s : ℤ) :
    (PaperLib.CategoryTheory.negligibleIdeal (ChowMotives k)).hom
      ((chowTateLineBundle k).line r) ((chowTateLineBundle k).line s) = ⊥ :=
  negligibleIdeal_hom_tateLine_eq_bot (fultonCorrespondenceRing k) r s

/-- The Tate line `(chowTateLineBundle k).line 1` is an even line object in `ChowMotives k`. -/
@[megatheorem_corollary]
theorem isEvenLineObject_chowTateLine_one (k : Type u) [Field k] :
    TauCeti.IsEvenLineObject ((chowTateLineBundle k).line 1) :=
  isEvenLineObject_tateLine_one (fultonCorrespondenceRing k)

/-- **Motivic Poincaré duality**
`(SmProj.chowMotive X)ᘁ ≅ (chowTateLineBundle k).twistObj (SmProj.chowMotive X) X.dim` in
`ChowMotives k`. -/
@[expose, megatheorem_corollary]
noncomputable def SmProj.chowMotivePoincareDualityIso {k : Type u} [Field k]
    (X : AlgebraicGeometry.SmProj k) :
    (SmProj.chowMotive X)ᘁ ≅ (chowTateLineBundle k).twistObj (SmProj.chowMotive X) (X.dim : ℤ) :=
  motivePoincareDualityIso (fultonCorrespondenceRing k) X

/-- Every nonempty integral smooth projective `k`-scheme `X : SmProj k` has nontrivial
codimension-`0` motivic Chow group and nonzero Chow motive `¬ IsZero (SmProj.chowMotive X)`. -/
@[megatheorem_corollary]
theorem SmProj.not_isZero_chowMotive {k : Type u} [Field k] (X : AlgebraicGeometry.SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] :
    Nontrivial ((chowTateLineBundle k).line 0 ⟶ SmProj.chowMotive X) ∧
      ¬ IsZero (SmProj.chowMotive X) :=
  not_isZero_motiveOf (fultonCorrespondenceRing k) X

/-! ### 5. Artin `0`-Motives and Kimura's Theorem for Curves -/

/-- **Structure of `0`-dimensional Chow motives and Kimura finite-dimensionality of curves** in
`ChowMotives k`. -/
@[megatheorem_corollary]
theorem kimura_zero_and_curve_chowMotive_structure (k : Type u) [Field k] :
    (∀ [IsAlgClosed k] (Z : AlgebraicGeometry.SmProj k), Z.dim = 0 →
      ∃ r : ℕ, Nonempty (SmProj.chowMotive Z ≅ ⨁ fun _ : Fin r ↦ 𝟙_ (ChowMotives k))) ∧
    (∀ (C : AlgebraicGeometry.SmProj k), C.dim = 1 →
      TauCeti.IsKimuraFiniteDim (SmProj.chowMotive C)) := by
  have h := (fulton_chowMotive_and_hypersurface_pillars k).choose_spec
  exact ⟨h.2.1, h.2.2.1⟩

/-- Over an algebraically closed field `k`, every `0`-dimensional `Z : SmProj k` has Chow motive of
abelian type. -/
@[megatheorem_corollary]
theorem isAbelianTypeMotive_of_dim_eq_zero {k : Type u} [Field k] [IsAlgClosed k]
    {Z : AlgebraicGeometry.SmProj k} (hZ : Z.dim = 0) :
    TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive Z) := by
  obtain ⟨r, ⟨e⟩⟩ := (kimura_zero_and_curve_chowMotive_structure k).1 Z hZ
  exact (TauCeti.IsAbelianTypeMotive.biproduct _ fun _ ↦
    TauCeti.IsAbelianTypeMotive.tensorUnit).of_iso ⟨e.symm⟩

/-- Every `1`-dimensional `C : SmProj k` has Chow motive of abelian type. -/
@[megatheorem_corollary]
theorem isAbelianTypeMotive_of_dim_eq_one {k : Type u} [Field k] {C : AlgebraicGeometry.SmProj k}
    (hC : C.dim = 1) :
    TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive C) :=
  TauCeti.IsAbelianTypeMotive.of_mem ⟨C, hC, rfl⟩

/-- **Kimura finite-dimensionality of motives of abelian type** in `ChowMotives k`: every object in
`IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)` is Kimura finite-dimensional. -/
@[megatheorem_corollary]
theorem isKimuraFiniteDim_of_isAbelianTypeMotive {k : Type u} [Field k] {M : ChowMotives k}
    (hM : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k) M) :
    TauCeti.IsKimuraFiniteDim M :=
  hM.isKimuraFiniteDim (isEvenLineObject_chowTateLine_one k) fun _ hY ↦ by
    obtain ⟨C, hC, rfl⟩ := hY
    exact (kimura_zero_and_curve_chowMotive_structure k).2 C hC

/-- Over an algebraically closed field `k`, every `0`-dimensional `Z : SmProj k` has Kimura
finite-dimensional Chow motive. -/
@[megatheorem_corollary]
theorem isKimuraFiniteDim_of_dim_eq_zero {k : Type u} [Field k] [IsAlgClosed k]
    {Z : AlgebraicGeometry.SmProj k} (hZ : Z.dim = 0) :
    TauCeti.IsKimuraFiniteDim (SmProj.chowMotive Z) :=
  isKimuraFiniteDim_of_isAbelianTypeMotive (isAbelianTypeMotive_of_dim_eq_zero hZ)

/-- Over any field `k`, every `1`-dimensional `C : SmProj k` has Kimura finite-dimensional Chow
motive. -/
@[megatheorem_corollary]
theorem isKimuraFiniteDim_of_dim_eq_one {k : Type u} [Field k] {C : AlgebraicGeometry.SmProj k}
    (hC : C.dim = 1) :
    TauCeti.IsKimuraFiniteDim (SmProj.chowMotive C) :=
  (kimura_zero_and_curve_chowMotive_structure k).2 C hC

/-! ### 6. Katsura–Shioda–Manin Motivic Blowup Dominance -/

/-- **Katsura–Shioda–Manin motivic blowup dominance** in `ChowMotives k` (`1 ≤ d`, `2 ≤ m₁`,
`2 ≤ m₂`, `g₁ ≠ 0`, `g₂ ≠ 0`). -/
@[megatheorem_corollary]
theorem katsuraShioda_manin_blowup_dominance_chowMotive (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {d m₁ m₂ : ℕ} (hd : 1 ≤ d) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)) :
    let hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let hs₁ := isSmoothHypersurfaceForm_left_of_splitHypersurfaceFinPoly_of_ne_zero
      hd h₁ h₂ hsplit hg₁
    let hs₂ := isSmoothHypersurfaceForm_right_of_splitHypersurfaceFinPoly_of_ne_zero
      hd h₁ h₂ hsplit hg₂
    let W₁ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs₁
    let W₂ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs₂
    let Z₁ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁)
      (isSmoothHypersurfaceForm_fermatConeFinPoly hd_ne hs₁)
    let Z₂ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂)
      (isSmoothHypersurfaceForm_fermatConeFinPoly hd_ne hs₂)
    let Z := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hsplit
    ∃ (Ytilde : AlgebraicGeometry.SmProj k) (hY : Ytilde.dim = m₁ + m₂ - 2)
      (π : Ytilde ⟶ Z₁.prod Z₂) (φ : Ytilde ⟶ Z)
      (pPush : SmProj.chowMotive Ytilde ⟶ SmProj.chowMotive (Z₁.prod Z₂))
      (excPush : ∀ _ : Fin (2 - 1),
        (chowTateLineBundle k).twistObj (SmProj.chowMotive (W₁.prod W₂)) (-1) ⟶
          SmProj.chowMotive Ytilde)
      (excPull : ∀ _ : Fin (2 - 1),
        SmProj.chowMotive Ytilde ⟶
          (chowTateLineBundle k).twistObj (SmProj.chowMotive (W₁.prod W₂)) (-1)),
      pPush = (embedPre (fultonCorrespondenceRing k)).map
        (covariantGraphRationalClass π 0 0 (by simp [Z₁, Z₂, hY]; omega)) ∧
      IsMotivicBlowupDecomp ((chowMotiveFunctor k).map π.op) pPush excPush excPull ∧
      ∃ r : Retract (SmProj.chowMotive Z) (SmProj.chowMotive Ytilde),
        r.i = (chowMotiveFunctor k).map φ.op := by
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs₁ := isSmoothHypersurfaceForm_left_of_splitHypersurfaceFinPoly_of_ne_zero
    hd h₁ h₂ hsplit hg₁
  have hs₂ := isSmoothHypersurfaceForm_right_of_splitHypersurfaceFinPoly_of_ne_zero
    hd h₁ h₂ hsplit hg₂
  exact (fulton_chowMotive_and_hypersurface_pillars k).choose_spec.2.2.2.1 hd hm₁ hm₂ hs₁ hs₂
    (isSmoothHypersurfaceForm_fermatConeFinPoly hd_ne hs₁)
    (isSmoothHypersurfaceForm_fermatConeFinPoly hd_ne hs₂) hsplit

/-- `2 ≤ d` specialization of `katsuraShioda_manin_blowup_dominance_chowMotive` without extra
nonvanishing hypotheses (discharging `g₁ ≠ 0` and `g₂ ≠ 0` automatically via Jacobian smoothness).
-/
@[megatheorem_corollary]
theorem katsuraShioda_manin_blowup_dominance_chowMotive_of_two_le (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {d m₁ m₂ : ℕ} (hd2 : 2 ≤ d) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)) :
    let hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let hs := (isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff hd2 hd_ne h₁ h₂).mp hsplit
    let W₁ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs.1
    let W₂ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs.2
    let Z₁ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁)
      (isSmoothHypersurfaceForm_fermatConeFinPoly hd_ne hs.1)
    let Z₂ := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂)
      (isSmoothHypersurfaceForm_fermatConeFinPoly hd_ne hs.2)
    let Z := AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hsplit
    ∃ (Ytilde : AlgebraicGeometry.SmProj k) (hY : Ytilde.dim = m₁ + m₂ - 2)
      (π : Ytilde ⟶ Z₁.prod Z₂) (φ : Ytilde ⟶ Z)
      (pPush : SmProj.chowMotive Ytilde ⟶ SmProj.chowMotive (Z₁.prod Z₂))
      (excPush : ∀ _ : Fin (2 - 1),
        (chowTateLineBundle k).twistObj (SmProj.chowMotive (W₁.prod W₂)) (-1) ⟶
          SmProj.chowMotive Ytilde)
      (excPull : ∀ _ : Fin (2 - 1),
        SmProj.chowMotive Ytilde ⟶
          (chowTateLineBundle k).twistObj (SmProj.chowMotive (W₁.prod W₂)) (-1)),
      pPush = (embedPre (fultonCorrespondenceRing k)).map
        (covariantGraphRationalClass π 0 0 (by simp [Z₁, Z₂, hY]; omega)) ∧
      IsMotivicBlowupDecomp ((chowMotiveFunctor k).map π.op) pPush excPush excPull ∧
      ∃ r : Retract (SmProj.chowMotive Z) (SmProj.chowMotive Ytilde),
        r.i = (chowMotiveFunctor k).map φ.op := by
  have : Nonempty (Fin m₁) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m₂) := ⟨⟨0, by omega⟩⟩
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := (isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff hd2 hd_ne h₁ h₂).mp hsplit
  exact katsuraShioda_manin_blowup_dominance_chowMotive k (by omega) hm₁ hm₂ h₁ h₂
    hs.1.ne_zero hs.2.ne_zero hsplit

/-- **Abelian-type motive transfer across Katsura–Shioda splittings (`1 ≤ d`)**: if `W₁, W₂, Z₁, Z₂`
have Chow motives of abelian type, then so does the split hypersurface `Z`. -/
@[megatheorem_corollary]
theorem isAbelianTypeMotive_hypersurfaceOfGeTwo_split {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {d m₁ m₂ : ℕ} (hd : 1 ≤ d) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (hm : 2 ≤ m₁ + m₂ := Nat.le_add_right_of_le hm₁)
    {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
    (hs₁ : IsSmoothHypersurfaceForm d g₁) (hs₂ : IsSmoothHypersurfaceForm d g₂)
    (hcone₁ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₁))
    (hcone₂ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₂))
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂))
    (hW₁ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs₁)))
    (hW₂ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs₂)))
    (hZ₁ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hcone₁)))
    (hZ₂ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂) hcone₂))) :
    TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm hsplit)) := by
  obtain ⟨Ytilde, _, π, φ, pPush, excPush, excPull, _, hblow, rZ, _⟩ :=
    (fulton_chowMotive_and_hypersurface_pillars k).choose_spec.2.2.2.1 hd hm₁ hm₂ hs₁ hs₂
      hcone₁ hcone₂ hsplit
  have hBase := (hZ₁.tensor hZ₂).of_iso ⟨(SmProj.chowMotiveProdIso _ _).symm⟩
  have hExc := ((hW₁.tensor hW₂).of_iso ⟨(SmProj.chowMotiveProdIso _ _).symm⟩).tateTwist (-1)
  have hYtilde := (TauCeti.IsAbelianTypeMotive.blowup_iff hblow).mpr ⟨hBase, fun _ ↦ hExc⟩
  exact hYtilde.of_retract ⟨rZ⟩

/-- **`2 ≤ d` abelian-type motive transfer across Katsura–Shioda splittings** without extra
nonvanishing hypotheses. -/
@[megatheorem_corollary]
theorem isAbelianTypeMotive_hypersurfaceOfGeTwo_split_of_two_le {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {d m₁ m₂ : ℕ} (hd2 : 2 ≤ d) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (hm : 2 ≤ m₁ + m₂ := Nat.le_add_right_of_le hm₁)
    {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
    {hs₁ : IsSmoothHypersurfaceForm d g₁} {hs₂ : IsSmoothHypersurfaceForm d g₂}
    {hcone₁ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₁)}
    {hcone₂ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₂)}
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂))
    (hW₁ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs₁)))
    (hW₂ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs₂)))
    (hZ₁ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hcone₁)))
    (hZ₂ : TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂) hcone₂))) :
    TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm hsplit)) :=
  isAbelianTypeMotive_hypersurfaceOfGeTwo_split (by omega) hm₁ hm₂ hm hs₁ hs₂ hcone₁ hcone₂ hsplit
    hW₁ hW₂ hZ₁ hZ₂

/-- **Kimura finite-dimensionality transfer across Katsura–Shioda splittings (`1 ≤ d`)**: if
`W₁, W₂, Z₁, Z₂` have Kimura finite-dimensional Chow motives, then so does `Z`. -/
@[megatheorem_corollary]
theorem isKimuraFiniteDim_hypersurfaceOfGeTwo_split {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {d m₁ m₂ : ℕ} (hd : 1 ≤ d) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (hm : 2 ≤ m₁ + m₂ := Nat.le_add_right_of_le hm₁)
    {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
    (hs₁ : IsSmoothHypersurfaceForm d g₁) (hs₂ : IsSmoothHypersurfaceForm d g₂)
    (hcone₁ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₁))
    (hcone₂ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₂))
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂))
    (hW₁ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs₁)))
    (hW₂ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs₂)))
    (hZ₁ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hcone₁)))
    (hZ₂ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂) hcone₂))) :
    TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm hsplit)) := by
  obtain ⟨Ytilde, _, π, φ, pPush, excPush, excPull, _, hblow, rZ, _⟩ :=
    (fulton_chowMotive_and_hypersurface_pillars k).choose_spec.2.2.2.1 hd hm₁ hm₂ hs₁ hs₂
      hcone₁ hcone₂ hsplit
  have hBase := (hZ₁.tensor hZ₂).of_iso (SmProj.chowMotiveProdIso _ _).symm
  have hExc := (TauCeti.IsKimuraFiniteDim.tateTwist_iff (isEvenLineObject_chowTateLine_one k) _
    (-1)).mpr ((hW₁.tensor hW₂).of_iso (SmProj.chowMotiveProdIso _ _).symm)
  have hYtilde := (TauCeti.IsKimuraFiniteDim.blowup_iff hblow).mpr ⟨hBase, fun _ ↦ hExc⟩
  exact hYtilde.of_retract rZ

/-- **`2 ≤ d` Kimura finite-dimensionality transfer across Katsura–Shioda splittings** without
extra nonvanishing hypotheses. -/
@[megatheorem_corollary]
theorem isKimuraFiniteDim_hypersurfaceOfGeTwo_split_of_two_le {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {d m₁ m₂ : ℕ} (hd2 : 2 ≤ d) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (hm : 2 ≤ m₁ + m₂ := Nat.le_add_right_of_le hm₁)
    {g₁ : MvPolynomial (Fin m₁) k} {g₂ : MvPolynomial (Fin m₂) k}
    {hs₁ : IsSmoothHypersurfaceForm d g₁} {hs₂ : IsSmoothHypersurfaceForm d g₂}
    {hcone₁ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₁)}
    {hcone₂ : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₂)}
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂))
    (hW₁ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₁ hs₁)))
    (hW₂ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm₂ hs₂)))
    (hZ₁ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₁) hcone₁)))
    (hZ₂ : TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive
        (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo (Nat.le_add_right_of_le hm₂) hcone₂))) :
    TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hm hsplit)) :=
  isKimuraFiniteDim_hypersurfaceOfGeTwo_split (by omega) hm₁ hm₂ hm hs₁ hs₂ hcone₁ hcone₂ hsplit
    hW₁ hW₂ hZ₁ hZ₂

/-! ### 7. Abelian-Type Motive of Cyclic Quartic K3 Surfaces -/

/-- **Abelian-type Chow motive of cyclic quartic K3 surfaces** `V_+(f(x₀, x₁, x₂) + x₃⁴) ⊂ ℙ³_k`. -/
@[megatheorem_corollary]
theorem cyclicQuarticK3_isAbelianTypeMotive (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {f : MvPolynomial (Fin 3) k} (hf : IsSmoothHypersurfaceForm 4 f)
    (h4 : 2 ≤ 4 := by decide)
    (hcone : IsSmoothHypersurfaceForm 4 (fermatConeFinPoly 4 f) :=
      isSmoothHypersurfaceForm_fermatConeFinPoly (by norm_num : (4 : k) ≠ 0) hf) :
    TauCeti.IsAbelianTypeMotive (curveChowMotives k) (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo h4 hcone)) :=
  (fulton_chowMotive_and_hypersurface_pillars k).choose_spec.2.2.2.2.1 hf h4 hcone

/-- Every smooth cyclic quartic K3 surface `V_+(f(x₀, x₁, x₂) + x₃⁴) ⊂ ℙ³_k` over an algebraically
closed characteristic-zero field `k` has Kimura finite-dimensional Chow motive. -/
@[megatheorem_corollary]
theorem cyclicQuarticK3_isKimuraFiniteDim (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {f : MvPolynomial (Fin 3) k} (hf : IsSmoothHypersurfaceForm 4 f)
    (h4 : 2 ≤ 4 := by decide)
    (hcone : IsSmoothHypersurfaceForm 4 (fermatConeFinPoly 4 f) :=
      isSmoothHypersurfaceForm_fermatConeFinPoly (by norm_num : (4 : k) ≠ 0) hf) :
    TauCeti.IsKimuraFiniteDim
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo h4 hcone)) :=
  isKimuraFiniteDim_of_isAbelianTypeMotive (cyclicQuarticK3_isAbelianTypeMotive k hf h4 hcone)

/-! ### 8. Lefschetz–Kleiman Odd-Hypersurface Chow–Künneth Decomposition -/

/-- **Lefschetz–Kleiman odd-hypersurface Chow–Künneth decomposition** in `ChowMotives k`. -/
@[megatheorem_corollary]
theorem lefschetz_odd_hypersurface_chowKunneth (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {n d : ℕ} (hn : Odd n) (hd : 0 < d)
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G) :
    HasOddHypersurfaceChowKunneth (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurface hG)) :=
  (fulton_chowMotive_and_hypersurface_pillars k).choose_spec.2.2.2.2.2 hn hd hG

/-- `SmProj.hypersurfaceOfGeTwo` specialization of `lefschetz_odd_hypersurface_chowKunneth` for odd
`N - 2`. -/
@[megatheorem_corollary]
theorem hasOddHypersurfaceChowKunneth_hypersurfaceOfGeTwo (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {N d : ℕ} (hN : 2 ≤ N) (hn : Odd (N - 2)) (hd : 0 < d)
    {G : MvPolynomial (Fin N) k} (hG : IsSmoothHypersurfaceForm d G) :
    HasOddHypersurfaceChowKunneth (chowTateLineBundle k)
      (SmProj.chowMotive (AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo hN hG)) :=
  lefschetz_odd_hypersurface_chowKunneth k hn hd
    ((IsSmoothHypersurfaceForm.rename_iff (finCongr (Nat.sub_add_cancel hN).symm)).mpr hG)

end PaperLib.AlgebraicGeometry
