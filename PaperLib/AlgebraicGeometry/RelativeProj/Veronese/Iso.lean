module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Projective
public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Factorization
public import PaperLib.AlgebraicGeometry.RelativeProj.Veronese.Sections

/-!
# Canonical Veronese Isomorphisms of Relative `Proj`

When every homogeneous component `A.X n` of an `ℕ`-graded commutative `𝒪_X`-algebra `A` is
quasi-coherent and `[NeZero d]` (`d ≥ 1`), gluing the affine chart Veronese isomorphisms
`relativeProjVeroneseChartIso A d U : Proj ((A.veronese d)(U)) ≅ Proj (A(U))` yields a unique
scheme isomorphism `A.relativeProjVeroneseIso d : Proj_X(A^{(d)}) ≅ Proj_X(A)` compatible with
`relativeProjToBase`, `relativeProjToRelativeSpecZero` (via `degreeZeroAlgebraVeroneseIso`), and
graded algebra morphisms satisfying the irrelevant-ideal condition on affine opens.

## Main declarations

* `CategoryTheory.CommMon.irrelevant_veronese_le_map`: stability of the irrelevant-ideal condition
  under passing to the `d`-th Veronese algebra (`[NeZero d]`).
* `CategoryTheory.CommMon.relativeProjVeroneseChartIso`, `relativeProjVeroneseChartIso_def`,
  `relativeProjVeroneseChartIso_hom_toSpecCoeff`: affine-chart Veronese scheme isomorphisms and
  compatibility with `Proj.toSpecCoeff`.
* `CategoryTheory.CommMon.relativeProjVeroneseFunctorIso`, `relativeProjVeroneseIso`,
  `relativeProjCover_f_relativeProjVeroneseIso_hom`,
  `relativeProjCover_f_relativeProjVeroneseIso_inv`, `relativeProjVeroneseIso_hom_unique`:
  gluing the chart isomorphisms into the unique canonical Veronese isomorphism
  `Proj_X(A^{(d)}) ≅ Proj_X(A)`.
* `CategoryTheory.CommMon.relativeProjVeroneseIso_hom_relativeProjToBase`,
  `relativeProjVeroneseIso_inv_relativeProjToBase`,
  `degreeZeroAlgebraVeroneseIso`,
  `relativeProjVeroneseIso_hom_relativeProjToRelativeSpecZero`,
  `relativeProjMap_veroneseMap_relativeProjVeroneseIso_hom`: compatibility with
  `relativeProjToBase`, `relativeProjToRelativeSpecZero`, and contravariant naturality along
  graded algebra morphisms.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjVeroneseIso`,
  `relativeProjVeroneseIso_hom_relativeProjToBase`,
  `relativeProjVeroneseIso_inv_relativeProjToBase`: bundled Veronese isomorphism on
  `GradedQuasicoherentAlgebra X`.
-/

public section

open CategoryTheory Limits MonoidalCategory DirectSum HomogeneousLocalization

universe u

section RingLevelVeroneseNaturality
open AlgebraicGeometry
private def veroneseGradeMap {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (d : ℕ) :
    GradedRing.veroneseGrade 𝒜 d →+*ᵍ GradedRing.veroneseGrade ℬ d where
  toFun x := ⟨f x.1, (GradedRing.mem_veroneseSubring_iff ℬ).mpr fun i hi ↦ by
    have hval := f.map_directSumDecompose (x := x.1) (i := i)
    have hx := (GradedRing.mem_veroneseSubring_iff 𝒜).mp x.2 i hi
    simpa only [hx, map_zero] using hval.symm⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_mem hx := (GradedRing.mem_veroneseGrade_iff ℬ).mpr
    (f.map_mem ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hx))

private lemma coe_veroneseGradeMap {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (d : ℕ) (x : GradedRing.veroneseSubring 𝒜 d) :
    ((veroneseGradeMap f d x : GradedRing.veroneseSubring ℬ d) : B) = f (x : A) := rfl

private lemma mem_closure_map_grade_mul_zero_of_irrelevant_le
    {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    ∀ k : ℕ, 0 < k → ∀ x ∈ ℬ k,
      x ∈ AddSubgroup.closure {z : B | ∃ a ∈ 𝒜 k, ∃ c ∈ ℬ 0, z = f a * c} := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk x hx
    let S (n : ℕ) : AddSubgroup B :=
      AddSubgroup.closure {z : B | ∃ a ∈ 𝒜 n, ∃ c ∈ ℬ 0, z = f a * c}
    have hspan : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f.toRingHom ≤
        Ideal.span {u : B | ∃ m > 0, ∃ a ∈ 𝒜 m, u = f a} := by
      rw [Ideal.map, Ideal.span_le]; rintro _ ⟨a, ha, rfl⟩; classical
      rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum]
      refine Ideal.sum_mem _ fun m _ ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h0 : (DirectSum.decompose 𝒜 a 0 : A) = 0 :=
          (HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).mp ha
        rw [h0, map_zero]; exact zero_mem _
      · exact Ideal.subset_span ⟨m, hm, _, (DirectSum.decompose 𝒜 a m).2, rfl⟩
    have hstep : ∀ u ∈ Ideal.span {u : B | ∃ m > 0, ∃ a ∈ 𝒜 m, u = f a},
        ∀ y : B, GradedRing.proj ℬ k (y * u) ∈ S k := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hu =>
        intro y; obtain ⟨m, hm, a, ha, rfl⟩ := hu; classical
        rw [← DirectSum.sum_support_decompose ℬ y, Finset.sum_mul, map_sum]
        refine sum_mem fun r _ ↦ ?_
        have hfa : f a ∈ ℬ m := f.map_mem ha
        by_cases hrm : r + m = k
        · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ
              (hrm ▸ SetLike.mul_mem_graded (DirectSum.decompose ℬ y r).2 hfa)]
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · obtain rfl : m = k := by omega
            rw [_root_.mul_comm]
            exact AddSubgroup.subset_closure ⟨a, ha, _, (DirectSum.decompose ℬ y 0).2, rfl⟩
          · have hmul : ∀ w ∈ S r, w * f a ∈ S k := fun w hw ↦ by
              induction hw using AddSubgroup.closure_induction with
              | mem _ hz =>
                obtain ⟨a', ha', c, hc, rfl⟩ := hz
                rw [show f a' * c * f a = f (a' * a) * c by rw [map_mul]; ring]
                exact AddSubgroup.subset_closure
                  ⟨a' * a, hrm ▸ SetLike.mul_mem_graded ha' ha, c, hc, rfl⟩
              | zero => simp
              | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
              | neg _ _ h₁ => rw [neg_mul]; exact neg_mem h₁
            exact hmul _ (ih r (by omega) hr _ (DirectSum.decompose ℬ y r).2)
        · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne ℬ
              (SetLike.mul_mem_graded (DirectSum.decompose ℬ y r).2 hfa) hrm]
          exact zero_mem _
      | zero => intro _; simp
      | add _ _ _ _ h₁ h₂ => intro y; rw [mul_add, map_add]; exact add_mem (h₁ y) (h₂ y)
      | smul r _ _ hu =>
        intro y; change GradedRing.proj ℬ k (y * (r * _)) ∈ S k
        rw [← _root_.mul_assoc]; exact hu (y * r)
    have hp := hstep x (hspan (hf (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hk hx))) 1
    rwa [_root_.one_mul, GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ hx] at hp

private lemma irrelevant_veroneseGrade_le_map
    {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (d : ℕ) [NeZero d]
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    HomogeneousIdeal.irrelevant (GradedRing.veroneseGrade ℬ d) ≤
      (HomogeneousIdeal.irrelevant (GradedRing.veroneseGrade 𝒜 d)).map (veroneseGradeMap f d) := by
  rw [HomogeneousIdeal.irrelevant_le]; intro n hn x hx
  have hcl := mem_closure_map_grade_mul_zero_of_irrelevant_le f hf (n * d)
    (Nat.mul_pos hn (NeZero.pos d)) (x : B) ((GradedRing.mem_veroneseGrade_iff ℬ).mp hx)
  let I := ((HomogeneousIdeal.irrelevant (GradedRing.veroneseGrade 𝒜 d)).map
    (veroneseGradeMap f d)).toIdeal
  let G : AddSubgroup B :=
    { carrier := {b : B | ∃ y ∈ I, (y : B) = b}
      zero_mem' := ⟨0, I.zero_mem, rfl⟩
      add_mem' := by rintro _ _ ⟨y₁, h₁, rfl⟩ ⟨y₂, h₂, rfl⟩; exact ⟨y₁ + y₂, I.add_mem h₁ h₂, rfl⟩
      neg_mem' := by rintro _ ⟨y, h, rfl⟩; exact ⟨-y, I.neg_mem h, rfl⟩ }
  have hle : AddSubgroup.closure {z : B | ∃ a ∈ 𝒜 (n * d), ∃ c ∈ ℬ 0, z = f a * c} ≤ G := by
    rw [AddSubgroup.closure_le]; rintro _ ⟨a, ha, c, hc, rfl⟩
    let aV : GradedRing.veroneseSubring 𝒜 d := ⟨a, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 ha⟩
    let cV : GradedRing.veroneseSubring ℬ d :=
      ⟨c, GradedRing.mem_veroneseSubring_of_mem_mul ℬ (n := 0) (by simpa [Nat.zero_mul] using hc)⟩
    exact ⟨veroneseGradeMap f d aV * cV, I.mul_mem_right cV (Ideal.mem_map_of_mem
      (veroneseGradeMap f d).toRingHom (HomogeneousIdeal.mem_irrelevant_of_mem _ hn
        ((GradedRing.mem_veroneseGrade_iff 𝒜).mpr ha))), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle hcl
  exact (Subtype.ext hyx : y = x) ▸ hy

private lemma map_veroneseIso_hom
    {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (d : ℕ) [NeZero d]
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    Proj.map (veroneseGradeMap f d)
        (irrelevant_veroneseGrade_le_map f d hf) ≫ (Proj.veroneseIso 𝒜 d).hom =
      (Proj.veroneseIso ℬ d).hom ≫ Proj.map f hf := by
  let g := veroneseGradeMap f d; let hg := irrelevant_veroneseGrade_le_map f d hf
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun ⟨i, x, hx⟩ ↦ ?_
  have hi : 0 < (i : ℕ) := i.2
  change Proj.awayι (GradedRing.veroneseGrade ℬ d) (g x) (g.2 hx) hi ≫ _ =
    Proj.awayι (GradedRing.veroneseGrade ℬ d) (g x) (g.2 hx) hi ≫ _
  rw [Proj.awayι_comp_map_assoc g hg hi x hx,
    Proj.awayι_veroneseIso_hom 𝒜 d hi x hx,
    Proj.awayι_veroneseIso_hom_assoc ℬ d hi (g x) (g.2 hx)]
  have hxA : (x : A) ∈ 𝒜 ((i : ℕ) * d) := (GradedRing.mem_veroneseGrade_iff 𝒜).mp hx
  have hid : 0 < (i : ℕ) * d := Nat.mul_pos hi (NeZero.pos d)
  have haway := Proj.awayι_comp_map f hf hid (x : A) hxA
  have hR := (congrArg (Spec.map (CommRingCat.ofHom
    (veroneseAwayRingEquiv ℬ d (g x) (g.2 hx)).symm.toRingHom) ≫ ·) haway).trans
      ((Spec.map_comp_assoc _ _ _).symm.trans <| congrArg
        (fun k ↦ Spec.map k ≫ Proj.awayι 𝒜 (x : A) hxA hid) (CommRingCat.ofHom_comp _ _).symm)
  have hL : Spec.map (CommRingCat.ofHom (Away.map g x)) ≫
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d x hx).symm.toRingHom) ≫
      Proj.awayι 𝒜 (x : A) hxA hid =
      Spec.map (CommRingCat.ofHom
        ((Away.map g x).comp (veroneseAwayRingEquiv 𝒜 d x hx).symm.toRingHom)) ≫
      Proj.awayι 𝒜 (x : A) hxA hid :=
    (Spec.map_comp_assoc _ _ _).symm.trans <| congrArg
      (fun k ↦ Spec.map k ≫ Proj.awayι 𝒜 (x : A) hxA hid) (CommRingCat.ofHom_comp _ _).symm
  refine hL.trans (Eq.trans (congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r) ≫
    Proj.awayι 𝒜 (x : A) hxA hid) ?_) hR.symm)
  refine RingHom.ext fun z ↦ (veroneseAwayRingEquiv ℬ d (g x) (g.2 hx)).injective ?_
  have hR_app : (veroneseAwayRingEquiv ℬ d (g x) (g.2 hx))
      (((veroneseAwayRingEquiv ℬ d (g x) (g.2 hx)).symm.toRingHom.comp (Away.map f (x : A))) z) =
      Away.map f (x : A) z :=
    (veroneseAwayRingEquiv ℬ d (g x) (g.2 hx)).apply_symm_apply (Away.map f (x : A) z)
  refine Eq.trans ?_ hR_app.symm
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hxA z
  change (veroneseAwayRingEquiv ℬ d (g x) (g.2 hx))
      (Away.map g x ((veroneseAwayRingEquiv 𝒜 d x hx).symm (Away.mk 𝒜 hxA k a ha))) =
    Away.map f (x : A) (Away.mk 𝒜 hxA k a ha)
  rw [veroneseAwayRingEquiv_symm_mk 𝒜 d x hx k a ha, Away.map_mk, veroneseAwayRingEquiv_mk,
    Away.map_mk]; rfl

private lemma irrelevant_le_map_of_gradedEquiv
    {A B A' B' σ τ σ' τ' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    [SetLike σ' A'] [AddSubgroupClass σ' A'] [SetLike τ' B'] [AddSubgroupClass τ' B']
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒜' : ℕ → σ'} {ℬ' : ℕ → τ'}
    [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒜'] [GradedRing ℬ']
    (f : 𝒜 →+*ᵍ ℬ) (f' : 𝒜' →+*ᵍ ℬ')
    (eA : 𝒜' →+*ᵍ 𝒜) (eAinv : 𝒜 →+*ᵍ 𝒜') (heA_r : Function.RightInverse eAinv eA)
    (eB : ℬ' →+*ᵍ ℬ) (eBinv : ℬ →+*ᵍ ℬ') (heB_l : Function.LeftInverse eBinv eB)
    (hcomm : ∀ x, eB (f' x) = f (eA x))
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    HomogeneousIdeal.irrelevant ℬ' ≤ (HomogeneousIdeal.irrelevant 𝒜').map f' := by
  rw [HomogeneousIdeal.irrelevant_le]; intro n hn x hx
  have hx1 := hf (HomogeneousIdeal.mem_irrelevant_of_mem _ hn (eB.map_mem hx))
  have hinv : eBinv (eB x) ∈ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f.toRingHom).map
      eBinv.toRingHom :=
    Ideal.mem_map_of_mem eBinv.toRingHom hx1
  rw [heB_l x] at hinv
  have hle : ((HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f.toRingHom).map eBinv.toRingHom ≤
      (HomogeneousIdeal.irrelevant 𝒜').toIdeal.map f'.toRingHom := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]; intro y hy
    have hy' : eAinv y ∈ HomogeneousIdeal.irrelevant 𝒜' := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
      have h0 := eAinv.map_directSumDecompose (x := y) (i := 0)
      have hy0 : (DirectSum.decompose 𝒜 y 0 : A) = 0 :=
        (GradedRing.proj_apply 𝒜 0 y).symm.trans ((HomogeneousIdeal.mem_irrelevant_iff 𝒜 y).mp hy)
      simpa only [hy0, map_zero] using h0.symm
    have hc := hcomm (eAinv y)
    rw [heA_r y] at hc
    rw [Ideal.mem_comap, RingHom.comp_apply]
    change eBinv (f y) ∈ _
    rw [← hc, heB_l]
    exact Ideal.mem_map_of_mem f'.toRingHom hy'
  exact hle hinv

private lemma map_mapIso_veroneseIso_hom
    {A B A' B' σ τ σ' τ' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    [SetLike σ' A'] [AddSubgroupClass σ' A'] [SetLike τ' B'] [AddSubgroupClass τ' B']
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒜' : ℕ → σ'} {ℬ' : ℕ → τ'}
    [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒜'] [GradedRing ℬ']
    (d : ℕ) [NeZero d] (f : 𝒜 →+*ᵍ ℬ) (fd : 𝒜' →+*ᵍ ℬ')
    (eA : 𝒜' →+*ᵍ GradedRing.veroneseGrade 𝒜 d) (eAinv : GradedRing.veroneseGrade 𝒜 d →+*ᵍ 𝒜')
    (heA_l : Function.LeftInverse eAinv eA) (heA_r : Function.RightInverse eAinv eA)
    (eB : ℬ' →+*ᵍ GradedRing.veroneseGrade ℬ d) (eBinv : GradedRing.veroneseGrade ℬ d →+*ᵍ ℬ')
    (heB_l : Function.LeftInverse eBinv eB) (heB_r : Function.RightInverse eBinv eB)
    (hcomm : ∀ x, ((eB (fd x) : GradedRing.veroneseSubring ℬ d) : B) =
      f ((eA x : GradedRing.veroneseSubring 𝒜 d) : A))
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hfd : HomogeneousIdeal.irrelevant ℬ' ≤ (HomogeneousIdeal.irrelevant 𝒜').map fd) :
    Proj.map fd hfd ≫ (Proj.mapIso eAinv eA heA_l heA_r ≪≫
        Proj.veroneseIso 𝒜 d).hom =
      (Proj.mapIso eBinv eB heB_l heB_r ≪≫
        Proj.veroneseIso ℬ d).hom ≫ Proj.map f hf := by
  have hA := congrArg (· ≫ (Proj.veroneseIso 𝒜 d).hom)
    (Proj.mapIso_hom eAinv eA heA_l heA_r)
  have hB := congrArg (· ≫ (Proj.veroneseIso ℬ d).hom)
    (Proj.mapIso_hom eBinv eB heB_l heB_r)
  change Proj.map fd hfd ≫ ((Proj.mapIso eAinv eA heA_l heA_r).hom ≫
      (Proj.veroneseIso 𝒜 d).hom) =
    ((Proj.mapIso eBinv eB heB_l heB_r).hom ≫
      (Proj.veroneseIso ℬ d).hom) ≫ Proj.map f hf
  rw [hA, hB, Category.assoc, ← map_veroneseIso_hom f d hf, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (Proj.veroneseIso 𝒜 d).hom) ?_
  rw [← Proj.map_comp, ← Proj.map_comp]
  refine Proj.map_congr (GradedRingHom.ext fun y ↦ ?_) _ _
  have h2 : eB (fd (eAinv y)) = veroneseGradeMap f d y := Subtype.ext <| by
    rw [coe_veroneseGradeMap, hcomm (eAinv y), heA_r y]
  change fd (eAinv y) = eBinv (veroneseGradeMap f d y); rw [← h2, heB_l]

end RingLevelVeroneseNaturality

namespace CategoryTheory.CommMon
open _root_.AlgebraicGeometry Scheme.AffineZariskiSite
noncomputable section RelativeProjVeroneseIso
variable {X : Scheme.{u}}

private theorem eqToHom_tensor_mul {A : CommMon (GradedObject ℕ X.Modules)}
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') :
    (eqToHom (congrArg A.toMon.X hi) ⊗ₘ eqToHom (congrArg A.toMon.X hj)) ≫ A.toMon.mul i' j' =
      A.toMon.mul i j ≫ eqToHom (congrArg A.toMon.X (congrArg₂ (· + ·) hi hj)) := by
  subst hi hj; simp

private lemma eqToHom_comp_eqToHom_tensor {M₁ M₂ N₁ N₂ P₁ P₂ : X.Modules}
    (h₁ : M₁ = N₁) (h₂ : M₂ = N₂) (k₁ : N₁ = P₁) (k₂ : N₂ = P₂) :
    eqToHom (h₁.trans k₁) ⊗ₘ eqToHom (h₂.trans k₂) =
      (eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ (eqToHom k₁ ⊗ₘ eqToHom k₂) := by subst h₁ h₂ k₁ k₂; simp

private lemma directSum_of_eqToHom_app {A : CommMon (GradedObject ℕ X.Modules)}
    (U : X.Opens) {a b : ℕ} (h : a = b) (x : Γ(A.X a, U)) :
    DirectSum.of (fun n ↦ Γ(A.X n, U)) b ((eqToHom (congrArg A.X h)).app U x) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) a x := by subst h; simp

/-- If `φ : B ⟶ A` satisfies the unradicalized irrelevant-ideal condition on `U`, then so does
`veroneseMap φ d` for every `[NeZero d]`. -/
theorem irrelevant_veronese_le_map {B A : CommMon (GradedObject ℕ X.Modules)}
    (φ : B ⟶ A) (d : ℕ) [NeZero d] (U : X.Opens)
    (hφ : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map (gradedSectionsGradedHom φ U)) :
    HomogeneousIdeal.irrelevant ((A.veronese d).gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant ((B.veronese d).gradedSectionsGrading U)).map
        (gradedSectionsGradedHom (veroneseMap φ d) U) :=
  irrelevant_le_map_of_gradedEquiv
    (veroneseGradeMap (gradedSectionsGradedHom φ U) d)
    (gradedSectionsGradedHom (veroneseMap φ d) U)
    (B.veroneseSectionsGradedHom d U) (B.veroneseSectionsGradedHomInv d U)
    (B.veroneseSectionsGradedHom_rightInv d U)
    (A.veroneseSectionsGradedHom d U) (A.veroneseSectionsGradedHomInv d U)
    (A.veroneseSectionsGradedHom_leftInv d U)
    (fun x ↦ Subtype.ext <|
      (coe_veroneseSectionsGradedHom A d U _).trans <|
        (congrArg (fun z ↦ ((A.veroneseSectionsToSubalgebra d U z : _) : ⨁ m, Γ(A.X m, U)))
          (gradedSectionsGradedHom_apply (veroneseMap φ d) U x)).trans <|
          (veroneseSectionsToSubalgebra_gradedSectionsMap φ d U x).trans <|
            (gradedSectionsGradedHom_apply φ U _).symm.trans
              (congrArg (gradedSectionsGradedHom φ U) (coe_veroneseSectionsGradedHom B d U x).symm))
    (irrelevant_veroneseGrade_le_map (gradedSectionsGradedHom φ U) d hφ)

/-- Over any open `U ⊆ X`, the canonical chart Veronese scheme isomorphism
`Proj ((A.veronese d)(U)) ≅ Proj (A(U))` (`[NeZero d]`). -/
def relativeProjVeroneseChartIso (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    Proj ((A.veronese d).gradedSectionsGrading U) ≅ Proj (A.gradedSectionsGrading U) :=
  Proj.mapIso (A.veroneseSectionsGradedHomInv d U) (A.veroneseSectionsGradedHom d U)
    (A.veroneseSectionsGradedHom_leftInv d U) (A.veroneseSectionsGradedHom_rightInv d U) ≪≫
    Proj.veroneseIso (A.gradedSectionsGrading U) d

/-- Definitional expansion of `relativeProjVeroneseChartIso`. -/
theorem relativeProjVeroneseChartIso_def (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    relativeProjVeroneseChartIso A d U =
      Proj.mapIso (A.veroneseSectionsGradedHomInv d U) (A.veroneseSectionsGradedHom d U)
        (A.veroneseSectionsGradedHom_leftInv d U) (A.veroneseSectionsGradedHom_rightInv d U) ≪≫
        Proj.veroneseIso (A.gradedSectionsGrading U) d := by rfl

private lemma relativeProjVeroneseChartIso_hom_toSpecZero
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d] (U : X.Opens) :
    (relativeProjVeroneseChartIso A d U).hom ≫ Proj.toSpecZero (A.gradedSectionsGrading U) =
      Proj.toSpecZero ((A.veronese d).gradedSectionsGrading U) ≫
        Spec.map (CommRingCat.ofHom
          ((A.veroneseSectionsGradedHomInv d U).gradedZeroRingHom.comp
            (GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm.toRingHom)) :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (Proj.veroneseIso_hom_toSpecZero (A.gradedSectionsGrading U) d)).trans <|
      (congrArg (· ≫ _) (Proj.mapIso_hom _ _ _ _)).trans <|
        (Proj.map_toSpecZero_assoc _ _ _).trans <|
          congrArg (Proj.toSpecZero _ ≫ ·)
            ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.ofHom_comp _ _).symm))

private lemma coe_veroneseSectionsAlgEquiv_gradedZeroRingHom_veroneseZeroRingEquiv_symm
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d] (U : X.Opens)
    (z : A.gradedSectionsGrading U 0) :
    ((A.veroneseSectionsAlgEquiv d U
      (((A.veroneseSectionsGradedHomInv d U).gradedZeroRingHom
        ((GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm z) :
          (A.veronese d).gradedSectionsGrading U 0) :
        ⨁ n, Γ((A.veronese d).X n, U)) :
      GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
      ⨁ m, Γ(A.X m, U)) = (z : ⨁ m, Γ(A.X m, U)) := by
  let y0 := (GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm z
  rw [veroneseSectionsAlgEquiv_apply, ← coe_veroneseSectionsGradedHom,
    GradedRingHom.gradedZeroRingHom_apply_coe, A.veroneseSectionsGradedHom_rightInv d U y0.1]
  exact GradedRing.coe_veroneseZeroRingEquiv_symm_apply (A.gradedSectionsGrading U) d z

/-- `relativeProjVeroneseChartIso` commutes with `Proj.toSpecCoeff`. -/
@[reassoc (attr := simp)] theorem relativeProjVeroneseChartIso_hom_toSpecCoeff
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d] (U : X.Opens) :
    (relativeProjVeroneseChartIso A d U).hom ≫ Proj.toSpecCoeff (A.gradedSectionsGrading U) =
      Proj.toSpecCoeff ((A.veronese d).gradedSectionsGrading U) := by
  have h1 : (relativeProjVeroneseChartIso A d U).hom ≫
      Proj.toSpecCoeff (A.gradedSectionsGrading U) =
      Proj.toSpecZero ((A.veronese d).gradedSectionsGrading U) ≫
        Spec.map (CommRingCat.ofHom
          (((A.veroneseSectionsGradedHomInv d U).gradedZeroRingHom.comp
            (GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm.toRingHom).comp
            (algebraMap Γ(X, U) (A.gradedSectionsGrading U 0)))) :=
    (congrArg (_ ≫ ·) (Proj.toSpecCoeff_def (A.gradedSectionsGrading U))).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (relativeProjVeroneseChartIso_hom_toSpecZero A d U)).trans <|
          (Category.assoc _ _ _).trans <| congrArg (Proj.toSpecZero _ ≫ ·)
            ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.ofHom_comp _ _).symm))
  refine h1.trans ((congrArg (fun g ↦ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom g)) ?_).trans
    (Proj.toSpecCoeff_def ((A.veronese d).gradedSectionsGrading U)).symm)
  refine RingHom.ext fun r ↦ Subtype.ext <| (A.veroneseSectionsAlgEquiv d U).injective <|
    Subtype.ext ?_
  have hL := coe_veroneseSectionsAlgEquiv_gradedZeroRingHom_veroneseZeroRingEquiv_symm A d U
    (algebraMap Γ(X, U) (A.gradedSectionsGrading U 0) r)
  have hR : ((A.veroneseSectionsAlgEquiv d U
      ((algebraMap Γ(X, U) ((A.veronese d).gradedSectionsGrading U 0) r :
        (A.veronese d).gradedSectionsGrading U 0) : ⨁ n, Γ((A.veronese d).X n, U)) :
      GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) : ⨁ m, Γ(A.X m, U)) =
      algebraMap Γ(X, U) (⨁ m, Γ(A.X m, U)) r := by
    rw [SetLike.GradeZero.coe_algebraMap, (A.veroneseSectionsAlgEquiv d U).commutes r]
    rfl
  exact hL.trans ((SetLike.GradeZero.coe_algebraMap (A.gradedSectionsGrading U) r).trans hR.symm)

private lemma map_relativeProjVeroneseChartIso_hom
    {B A : CommMon (GradedObject ℕ X.Modules)} (d : ℕ) [NeZero d] {U V : X.Opens}
    (f : B.gradedSectionsGrading U →+*ᵍ A.gradedSectionsGrading V)
    (fd : (B.veronese d).gradedSectionsGrading U →+*ᵍ (A.veronese d).gradedSectionsGrading V)
    (hcomm : ∀ x, ((A.veroneseSectionsToSubalgebra d V (fd x) : _) : ⨁ m, Γ(A.X m, V)) =
      f ((B.veroneseSectionsToSubalgebra d U x : _) : ⨁ m, Γ(B.X m, U)))
    (hf : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map f)
    (hfd : HomogeneousIdeal.irrelevant ((A.veronese d).gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant ((B.veronese d).gradedSectionsGrading U)).map fd) :
    Proj.map fd hfd ≫ (relativeProjVeroneseChartIso B d U).hom =
      (relativeProjVeroneseChartIso A d V).hom ≫ Proj.map f hf :=
  map_mapIso_veroneseIso_hom d f fd
    (B.veroneseSectionsGradedHom d U) (B.veroneseSectionsGradedHomInv d U)
    (B.veroneseSectionsGradedHom_leftInv d U) (B.veroneseSectionsGradedHom_rightInv d U)
    (A.veroneseSectionsGradedHom d V) (A.veroneseSectionsGradedHomInv d V)
    (A.veroneseSectionsGradedHom_leftInv d V) (A.veroneseSectionsGradedHom_rightInv d V)
    (fun x ↦ by
      rw [coe_veroneseSectionsGradedHom, coe_veroneseSectionsGradedHom]
      exact hcomm x)
    hf hfd

/-- Natural isomorphism between the relative `Proj` gluing functors of `A.veronese d` and `A`. -/
def relativeProjVeroneseFunctorIso (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (d : ℕ) [NeZero d] :
    (A.veronese d).relativeProjGluingData.functor ≅ A.relativeProjGluingData.functor :=
  NatIso.ofComponents (fun U ↦ relativeProjVeroneseChartIso A d U.toOpens) fun {U V} i ↦
    map_relativeProjVeroneseChartIso_hom d
      (A.restrictGradedSectionsGradedHom ((toOpensFunctor X).map i))
      ((A.veronese d).restrictGradedSectionsGradedHom ((toOpensFunctor X).map i))
      (fun x ↦ by
        rw [CommMon.restrictGradedSectionsGradedHom_apply,
          CommMon.restrictGradedSectionsGradedHom_apply]
        exact A.veroneseSectionsToSubalgebra_restrictGradedSections d ((toOpensFunctor X).map i) x)
      (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
      ((A.veronese d).irrelevant_le_map_restrictGradedSections_toOpensFunctor i)

/-- Component evaluation of `relativeProjVeroneseFunctorIso` on an affine open `U`. -/
theorem relativeProjVeroneseFunctorIso_hom_app (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    (relativeProjVeroneseFunctorIso A d).hom.app U =
      (relativeProjVeroneseChartIso A d U.toOpens).hom := by rfl

/-- Inverse component evaluation of `relativeProjVeroneseFunctorIso` on an affine open `U`. -/
theorem relativeProjVeroneseFunctorIso_inv_app (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    (relativeProjVeroneseFunctorIso A d).inv.app U =
      (relativeProjVeroneseChartIso A d U.toOpens).inv := by rfl

/-- **Canonical Veronese isomorphism of relative projective spectra**: for every graded
quasi-coherent `𝒪_X`-algebra `A` and positive integer `d` (`[NeZero d]`),
`Proj_X(A^{(d)}) ≅ Proj_X(A)`. -/
def relativeProjVeroneseIso (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (d : ℕ) [NeZero d] :
    (A.veronese d).relativeProj ≅ A.relativeProj :=
  HasColimit.isoOfNatIso (relativeProjVeroneseFunctorIso A d)

/-- On every affine chart `U`, `(relativeProjVeroneseIso A d).hom` restricts to
`(relativeProjVeroneseChartIso A d U.toOpens).hom ≫ A.relativeProjCover.f U`. -/
@[reassoc (attr := simp)] theorem relativeProjCover_f_relativeProjVeroneseIso_hom
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    (A.veronese d).relativeProjCover.f U ≫ (relativeProjVeroneseIso A d).hom =
      (relativeProjVeroneseChartIso A d U.toOpens).hom ≫ A.relativeProjCover.f U :=
  HasColimit.ι_isoOfNatIso_hom (relativeProjVeroneseFunctorIso A d) U

/-- On every affine chart `U`, `(relativeProjVeroneseIso A d).inv` restricts to
`(relativeProjVeroneseChartIso A d U.toOpens).inv ≫ (A.veronese d).relativeProjCover.f U`. -/
@[reassoc (attr := simp)] theorem relativeProjCover_f_relativeProjVeroneseIso_inv
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    A.relativeProjCover.f U ≫ (relativeProjVeroneseIso A d).inv =
      (relativeProjVeroneseChartIso A d U.toOpens).inv ≫ (A.veronese d).relativeProjCover.f U :=
  HasColimit.ι_isoOfNatIso_inv (relativeProjVeroneseFunctorIso A d) U

/-- Uniqueness of the Veronese isomorphism from its affine-chart restrictions. -/
theorem relativeProjVeroneseIso_hom_unique
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (d : ℕ) [NeZero d] {v : (A.veronese d).relativeProj ⟶ A.relativeProj}
    (hv : ∀ U : X.AffineZariskiSite,
      (A.veronese d).relativeProjCover.f U ≫ v =
        (relativeProjVeroneseChartIso A d U.toOpens).hom ≫ A.relativeProjCover.f U) :
    v = (relativeProjVeroneseIso A d).hom :=
  (A.veronese d).relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦
    (hv U).trans (relativeProjCover_f_relativeProjVeroneseIso_hom A d U).symm

/-- `(relativeProjVeroneseIso A d).hom` commutes with the structure morphisms to `X`. -/
@[reassoc (attr := simp)] theorem relativeProjVeroneseIso_hom_relativeProjToBase
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (d : ℕ) [NeZero d] :
    (relativeProjVeroneseIso A d).hom ≫ A.relativeProjToBase =
      (A.veronese d).relativeProjToBase :=
  (A.veronese d).relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦
    (relativeProjCover_f_relativeProjVeroneseIso_hom_assoc A d U _).trans <|
      (congrArg (_ ≫ ·) (A.relativeProjCover_f_relativeProjToBase U)).trans <|
        (relativeProjVeroneseChartIso_hom_toSpecCoeff_assoc A d U.toOpens U.2.fromSpec).trans
          ((A.veronese d).relativeProjCover_f_relativeProjToBase U).symm

/-- `(relativeProjVeroneseIso A d).inv` commutes with the structure morphisms to `X`. -/
@[reassoc (attr := simp)] theorem relativeProjVeroneseIso_inv_relativeProjToBase
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (d : ℕ) [NeZero d] :
    (relativeProjVeroneseIso A d).inv ≫ (A.veronese d).relativeProjToBase =
      A.relativeProjToBase := by
  rw [Iso.inv_comp_eq, relativeProjVeroneseIso_hom_relativeProjToBase]

private lemma degreeZeroAlgebra_veronese_one (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ)
    (h : (A.veronese d).toMon.X 0 = A.toMon.X 0) :
    (A.veronese d).toMon.one ≫ eqToHom h = A.toMon.one := by
  rw [one_veronese, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma degreeZeroAlgebra_veronese_mul (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ)
    (h : (A.veronese d).toMon.X 0 = A.toMon.X 0) :
    (A.veronese d).toMon.mul 0 0 ≫ eqToHom h = (eqToHom h ⊗ₘ eqToHom h) ≫ A.toMon.mul 0 0 := by
  rw [mul_veronese, eqToHom_comp_eqToHom_tensor (A.veronese_toMon_X d 0) (A.veronese_toMon_X d 0)
    (congrArg A.toMon.X (Nat.zero_mul d)) (congrArg A.toMon.X (Nat.zero_mul d))]
  simp only [Category.assoc]
  rw [eqToHom_tensor_mul (A := A) (Nat.zero_mul d) (Nat.zero_mul d)]; simp only [eqToHom_trans]

private lemma degreeZeroAlgebra_veronese_mul_inv (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ)
    (h : A.toMon.X 0 = (A.veronese d).toMon.X 0) :
    A.toMon.mul 0 0 ≫ eqToHom h = (eqToHom h ⊗ₘ eqToHom h) ≫ (A.veronese d).toMon.mul 0 0 := by
  rw [mul_veronese, tensorHom_comp_tensorHom_assoc, eqToHom_trans,
    reassoc_of% (eqToHom_tensor_mul (A := A) (Nat.zero_mul d).symm (Nat.zero_mul d).symm),
    eqToHom_trans]

/-- Canonical isomorphism `(A.veronese d).degreeZeroAlgebra ≅ A.degreeZeroAlgebra`. -/
def degreeZeroAlgebraVeroneseIso (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) :
    (A.veronese d).degreeZeroAlgebra ≅ A.degreeZeroAlgebra :=
  let h : (A.veronese d).degreeZeroAlgebra.toMon.X = A.degreeZeroAlgebra.toMon.X :=
    ((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0)).trans
      ((congrArg A.X (Nat.zero_mul d)).trans A.degreeZeroAlgebra_X.symm)
  { hom := CommMon.homMk (Mon.Hom.mk'
      (M := (A.veronese d).degreeZeroAlgebra.toMon) (N := A.degreeZeroAlgebra.toMon) (eqToHom h)
      (degreeZeroAlgebra_veronese_one A d h) (degreeZeroAlgebra_veronese_mul A d h))
    inv := CommMon.homMk (Mon.Hom.mk'
      (M := A.degreeZeroAlgebra.toMon) (N := (A.veronese d).degreeZeroAlgebra.toMon)
      (eqToHom h.symm)
      (one_veronese A d).symm
      (degreeZeroAlgebra_veronese_mul_inv A d h.symm))
    hom_inv_id := CommMon.hom_ext _ _ ((eqToHom_trans h h.symm).trans (eqToHom_refl _ _))
    inv_hom_id := CommMon.hom_ext _ _ ((eqToHom_trans h.symm h).trans (eqToHom_refl _ _)) }

/-- Underlying module morphism of `(degreeZeroAlgebraVeroneseIso A d).hom`. -/
@[simp]
theorem degreeZeroAlgebraVeroneseIso_hom_hom (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) :
    (degreeZeroAlgebraVeroneseIso A d).hom.hom.hom =
      eqToHom (((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0)).trans
        ((congrArg A.X (Nat.zero_mul d)).trans A.degreeZeroAlgebra_X.symm)) := by rfl

/-- Underlying module morphism of `(degreeZeroAlgebraVeroneseIso A d).inv`. -/
@[simp]
theorem degreeZeroAlgebraVeroneseIso_inv_hom (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) :
    (degreeZeroAlgebraVeroneseIso A d).inv.hom.hom =
      eqToHom (((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0)).trans
        ((congrArg A.X (Nat.zero_mul d)).trans A.degreeZeroAlgebra_X.symm)).symm := by rfl

private lemma directSum_of_veroneseSectionCast_degreeZero_inv
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) (U : X.Opens)
    (x : Γ(A.degreeZeroAlgebra.X, U)) :
    DirectSum.of (fun m ↦ Γ(A.X m, U)) (0 * d)
        (veroneseSectionCast A d U 0 ((degreeZeroAlgebraVeroneseIso A d).inv.hom.hom.app U x)) =
      DirectSum.of (fun m ↦ Γ(A.X m, U)) 0 x := by
  have h : ∀ (M N : X.Modules) (hM : M = A.X 0) (hN : N = A.X (0 * d))
      (hMN : M = N) (y : Γ(M, U)),
      DirectSum.of (fun m ↦ Γ(A.X m, U)) (0 * d) ((eqToHom hN).app U ((eqToHom hMN).app U y)) =
        DirectSum.of (fun m ↦ Γ(A.X m, U)) 0 ((eqToHom hM).app U y) := by
    intro M N hM hN hMN y; subst hM hN; exact directSum_of_eqToHom_app U (Nat.zero_mul d).symm y
  have h0 := h A.degreeZeroAlgebra.X (A.veronese d).degreeZeroAlgebra.X
    A.degreeZeroAlgebra_X ((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0))
    (((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0)).trans
      ((congrArg A.X (Nat.zero_mul d)).trans A.degreeZeroAlgebra_X.symm)).symm x
  have hL : veroneseSectionCast A d U 0 ((degreeZeroAlgebraVeroneseIso A d).inv.hom.hom.app U x) =
      (eqToHom ((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0))).app U
        ((eqToHom (((A.veronese d).degreeZeroAlgebra_X.trans (A.veronese_X d 0)).trans
          ((congrArg A.X (Nat.zero_mul d)).trans A.degreeZeroAlgebra_X.symm)).symm).app U x) :=
    veroneseSectionCast_apply A d U 0 _
  exact (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) (0 * d)) hL).trans <|
    h0.trans (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) 0) (by
      change (eqToHom (rfl : A.X 0 = A.X 0)).app U x = x; simp; rfl))

private lemma veroneseSections_gradedZeroRingHom_degreeZeroSectionsAlgEquiv
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d] (U : X.Opens) :
    ((A.veroneseSectionsGradedHomInv d U).gradedZeroRingHom.comp
        (GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm.toRingHom).comp
        (A.degreeZeroSectionsAlgEquiv U).toRingHom =
      ((A.veronese d).degreeZeroSectionsAlgEquiv U).toRingHom.comp
        (CommMon.sectionsAlgHom (A := A.degreeZeroAlgebra) (B := (A.veronese d).degreeZeroAlgebra)
          (degreeZeroAlgebraVeroneseIso A d).inv U).toRingHom := by
  refine RingHom.ext fun x ↦ Subtype.ext <| (A.veroneseSectionsAlgEquiv d U).injective <|
    Subtype.ext ?_
  change ((A.veroneseSectionsAlgEquiv d U
      (((A.veroneseSectionsGradedHomInv d U).gradedZeroRingHom
        ((GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm
          (A.degreeZeroSectionsAlgEquiv U x)) : _) : _) : _) : ⨁ m, Γ(A.X m, U)) =
    ((A.veroneseSectionsAlgEquiv d U
      ((((A.veronese d).degreeZeroSectionsAlgEquiv U
        (CommMon.sectionsAlgHom (A := A.degreeZeroAlgebra) (B := (A.veronese d).degreeZeroAlgebra)
          (degreeZeroAlgebraVeroneseIso A d).inv U x)) : _) : _) : _) : ⨁ m, Γ(A.X m, U))
  have hL1 := coe_veroneseSectionsAlgEquiv_gradedZeroRingHom_veroneseZeroRingEquiv_symm A d U
    (A.degreeZeroSectionsAlgEquiv U x)
  have hL2 : ((A.degreeZeroSectionsAlgEquiv U x : _) : ⨁ m, Γ(A.X m, U)) =
      DirectSum.of (fun m ↦ Γ(A.X m, U)) 0 x := A.degreeZeroSectionsAlgEquiv_apply U x
  let s0 : Γ((A.veronese d).X 0, U) := (degreeZeroAlgebraVeroneseIso A d).inv.hom.hom.app U x
  have hR1 : (((A.veronese d).degreeZeroSectionsAlgEquiv U
      (CommMon.sectionsAlgHom (A := A.degreeZeroAlgebra) (B := (A.veronese d).degreeZeroAlgebra)
        (degreeZeroAlgebraVeroneseIso A d).inv U x) : _) : ⨁ m, Γ((A.veronese d).X m, U)) =
      DirectSum.of (fun m ↦ Γ((A.veronese d).X m, U)) 0 s0 :=
    ((A.veronese d).degreeZeroSectionsAlgEquiv_apply U _).trans <|
      congrArg (DirectSum.of (fun m ↦ Γ((A.veronese d).X m, U)) 0)
        (CommMon.sectionsAlgHom_apply (A := A.degreeZeroAlgebra)
          (B := (A.veronese d).degreeZeroAlgebra) (degreeZeroAlgebraVeroneseIso A d).inv U x)
  have hR2 : ((A.veroneseSectionsAlgEquiv d U
      (DirectSum.of (fun m ↦ Γ((A.veronese d).X m, U)) 0 s0) : _) : ⨁ m, Γ(A.X m, U)) =
      DirectSum.of (fun m ↦ Γ(A.X m, U)) 0 x :=
    (congrArg (fun w : GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d ↦
        (w : ⨁ m, Γ(A.X m, U))) (A.veroneseSectionsAlgEquiv_apply d U _)).trans <|
      (coe_veroneseSectionsToSubalgebra_of A d U 0 s0).trans
        (directSum_of_veroneseSectionCast_degreeZero_inv A d U x)
  exact (hL1.trans hL2).trans (hR2.symm.trans <|
    congrArg (fun z ↦ ((A.veroneseSectionsAlgEquiv d U z : _) : ⨁ m, Γ(A.X m, U))) hR1.symm)

private theorem chart_relativeProjVeronese_toRelativeSpecZero
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d] (U : X.Opens) :
    (relativeProjVeroneseChartIso A d U).hom ≫ Proj.toSpecZero (A.gradedSectionsGrading U) ≫
        Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U).toRingHom) =
      Proj.toSpecZero ((A.veronese d).gradedSectionsGrading U) ≫
        Spec.map (CommRingCat.ofHom ((A.veronese d).degreeZeroSectionsAlgEquiv U).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (CommMon.sectionsAlgHom (A := A.degreeZeroAlgebra)
          (B := (A.veronese d).degreeZeroAlgebra)
          (degreeZeroAlgebraVeroneseIso A d).inv U).toRingHom) := by
  let θA := CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U).toRingHom
  let θAd := CommRingCat.ofHom ((A.veronese d).degreeZeroSectionsAlgEquiv U).toRingHom
  let sφ := CommRingCat.ofHom (CommMon.sectionsAlgHom (A := A.degreeZeroAlgebra)
    (B := (A.veronese d).degreeZeroAlgebra) (degreeZeroAlgebraVeroneseIso A d).inv U).toRingHom
  let gv := CommRingCat.ofHom ((A.veroneseSectionsGradedHomInv d U).gradedZeroRingHom.comp
    (GradedRing.veroneseZeroRingEquiv (A.gradedSectionsGrading U) d).symm.toRingHom)
  have h1 : (relativeProjVeroneseChartIso A d U).hom ≫
      (Proj.toSpecZero (A.gradedSectionsGrading U) ≫ Spec.map θA) =
      Proj.toSpecZero ((A.veronese d).gradedSectionsGrading U) ≫ (Spec.map gv ≫ Spec.map θA) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Spec.map θA) (relativeProjVeroneseChartIso_hom_toSpecZero A d U)).trans
        (Category.assoc _ _ _)
  have h2 : θA ≫ gv = sφ ≫ θAd := CommRingCat.hom_ext
    (veroneseSections_gradedZeroRingHom_degreeZeroSectionsAlgEquiv A d U)
  have h3 : Spec.map gv ≫ Spec.map θA = Spec.map θAd ≫ Spec.map sφ :=
    (Spec.map_comp θA gv).symm.trans ((congrArg Spec.map h2).trans (Spec.map_comp sφ θAd))
  exact h1.trans (congrArg (Proj.toSpecZero ((A.veronese d).gradedSectionsGrading U) ≫ ·) h3)

/-- `(relativeProjVeroneseIso A d).hom` commutes with `relativeProjToRelativeSpecZero`. -/
theorem relativeProjVeroneseIso_hom_relativeProjToRelativeSpecZero
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (d : ℕ) [NeZero d] :
    (relativeProjVeroneseIso A d).hom ≫ A.relativeProjToRelativeSpecZero =
      (A.veronese d).relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (A := A.degreeZeroAlgebra)
          (B := (A.veronese d).degreeZeroAlgebra) (degreeZeroAlgebraVeroneseIso A d).inv := by
  refine (A.veronese d).relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ ?_
  let φ0 := (degreeZeroAlgebraVeroneseIso A d).inv
  let pZA := Proj.toSpecZero (A.gradedSectionsGrading U.toOpens)
  let pZAd := Proj.toSpecZero ((A.veronese d).gradedSectionsGrading U.toOpens)
  let sθA := Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom)
  let sθAd := Spec.map
    (CommRingCat.ofHom ((A.veronese d).degreeZeroSectionsAlgEquiv U.toOpens).toRingHom)
  let sφ := Spec.map (CommRingCat.ofHom (CommMon.sectionsAlgHom (A := A.degreeZeroAlgebra)
    (B := (A.veronese d).degreeZeroAlgebra) φ0 U.toOpens).toRingHom)
  let ιA₀ : Spec (.of Γ(A.degreeZeroAlgebra.X, U.toOpens)) ⟶ A.degreeZeroAlgebra.relativeSpec :=
    A.degreeZeroAlgebra.relativeSpecCover.f U
  let ιAd₀ : Spec (.of Γ((A.veronese d).degreeZeroAlgebra.X, U.toOpens)) ⟶
      (A.veronese d).degreeZeroAlgebra.relativeSpec :=
    (A.veronese d).degreeZeroAlgebra.relativeSpecCover.f U
  let gSpec : (A.veronese d).degreeZeroAlgebra.relativeSpec ⟶ A.degreeZeroAlgebra.relativeSpec :=
    CommMon.relativeSpecMap (A := A.degreeZeroAlgebra) (B := (A.veronese d).degreeZeroAlgebra) φ0
  let vc := (relativeProjVeroneseChartIso A d U.toOpens).hom
  have h1 : (A.veronese d).relativeProjCover.f U ≫
      ((relativeProjVeroneseIso A d).hom ≫ A.relativeProjToRelativeSpecZero) =
      (vc ≫ pZA ≫ sθA) ≫ ιA₀ :=
    (relativeProjCover_f_relativeProjVeroneseIso_hom_assoc A d U _).trans <|
      (congrArg (vc ≫ ·) (A.relativeProjCover_f_relativeProjToRelativeSpecZero U)).trans <|
        (congrArg (vc ≫ ·) (Category.assoc pZA sθA ιA₀).symm).trans
          (Category.assoc vc (pZA ≫ sθA) ιA₀).symm
  have h3 : (pZAd ≫ sθAd ≫ sφ) ≫ ιA₀ = pZAd ≫ sθAd ≫ (sφ ≫ ιA₀) :=
    (Category.assoc pZAd (sθAd ≫ sφ) ιA₀).trans (congrArg (pZAd ≫ ·) (Category.assoc sθAd sφ ιA₀))
  have h4 : ιAd₀ ≫ gSpec = sφ ≫ ιA₀ :=
    CommMon.relativeSpecCover_f_relativeSpecMap (A := A.degreeZeroAlgebra)
      (B := (A.veronese d).degreeZeroAlgebra) φ0 U
  have h5 : pZAd ≫ sθAd ≫ (ιAd₀ ≫ gSpec) =
      (A.veronese d).relativeProjCover.f U ≫
        ((A.veronese d).relativeProjToRelativeSpecZero ≫ gSpec) :=
    (congrArg (pZAd ≫ ·) (Category.assoc sθAd ιAd₀ gSpec).symm).trans <|
      (Category.assoc pZAd (sθAd ≫ ιAd₀) gSpec).symm.trans <|
        (congrArg (· ≫ gSpec)
          ((A.veronese d).relativeProjCover_f_relativeProjToRelativeSpecZero U).symm).trans
          (Category.assoc ((A.veronese d).relativeProjCover.f U)
            (A.veronese d).relativeProjToRelativeSpecZero gSpec)
  exact h1.trans <| (congrArg (· ≫ ιA₀)
    (chart_relativeProjVeronese_toRelativeSpecZero A d U.toOpens)).trans <|
    h3.trans <| (congrArg (pZAd ≫ sθAd ≫ ·) h4.symm).trans h5

/-- **Naturality of the Veronese isomorphism**: for any `φ : B ⟶ A` satisfying the irrelevant-ideal
condition on affine opens,
`CommMon.relativeProjMap (veroneseMap φ d) _ ≫ (relativeProjVeroneseIso B d).hom =
(relativeProjVeroneseIso A d).hom ≫ CommMon.relativeProjMap φ hφ`. -/
@[reassoc (attr := simp)] theorem relativeProjMap_veroneseMap_relativeProjVeroneseIso_hom
    {B A : CommMon (GradedObject ℕ X.Modules)}
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    (φ : B ⟶ A) (d : ℕ) [NeZero d]
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (gradedSectionsGradedHom φ U)) :
    CommMon.relativeProjMap (veroneseMap φ d)
        (fun U hU ↦ irrelevant_veronese_le_map φ d U (hφ U hU)) ≫
        (relativeProjVeroneseIso B d).hom =
      (relativeProjVeroneseIso A d).hom ≫ CommMon.relativeProjMap φ hφ :=
  (A.veronese d).relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ by
    let hφd := fun W hW ↦ irrelevant_veronese_le_map φ d W (hφ W hW)
    have hL1 := (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (relativeProjVeroneseIso B d).hom)
        ((CommMon.relativeProjCover_f_relativeProjMap (veroneseMap φ d) hφd U).trans
          (congrArg (· ≫ (B.veronese d).relativeProjCover.f U)
            (CommMon.relativeProjFunctorMap_app (veroneseMap φ d) hφd U)))).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (relativeProjCover_f_relativeProjVeroneseIso_hom B d U)).trans
            (Category.assoc _ _ _).symm
    have hR1 := (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ CommMon.relativeProjMap φ hφ)
        (relativeProjCover_f_relativeProjVeroneseIso_hom A d U)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) ((CommMon.relativeProjCover_f_relativeProjMap φ hφ U).trans
            (congrArg (· ≫ B.relativeProjCover.f U)
              (CommMon.relativeProjFunctorMap_app φ hφ U)))).trans
            (Category.assoc _ _ _).symm
    have hchart := map_relativeProjVeroneseChartIso_hom d (gradedSectionsGradedHom φ U.toOpens)
      (gradedSectionsGradedHom (veroneseMap φ d) U.toOpens)
      (fun x ↦ by
        rw [gradedSectionsGradedHom_apply, gradedSectionsGradedHom_apply]
        exact veroneseSectionsToSubalgebra_gradedSectionsMap φ d U.toOpens x)
      (hφ U.toOpens U.2) (hφd U.toOpens U.2)
    exact hL1.trans ((congrArg (· ≫ B.relativeProjCover.f U) hchart).trans hR1.symm)

end RelativeProjVeroneseIso
end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open _root_.AlgebraicGeometry

/-- Canonical Veronese scheme isomorphism `Proj_X(A^{(d)}) ≅ Proj_X(A)`. -/
@[expose] noncomputable def relativeProjVeroneseIso {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d] :
    ((veroneseFunctor X d).obj A).obj.relativeProj ≅ A.obj.relativeProj :=
  A.obj.relativeProjVeroneseIso d

/-- `(relativeProjVeroneseIso A d).hom` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjVeroneseIso_hom_relativeProjToBase {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d] :
    (relativeProjVeroneseIso A d).hom ≫ A.obj.relativeProjToBase =
      ((veroneseFunctor X d).obj A).obj.relativeProjToBase :=
  A.obj.relativeProjVeroneseIso_hom_relativeProjToBase d

/-- `(relativeProjVeroneseIso A d).inv` commutes with `relativeProjToBase`. -/
@[simp]
theorem relativeProjVeroneseIso_inv_relativeProjToBase {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d] :
    (relativeProjVeroneseIso A d).inv ≫ (A.obj.veronese d).relativeProjToBase =
      A.obj.relativeProjToBase := A.obj.relativeProjVeroneseIso_inv_relativeProjToBase d

/-- Associativity variant of `relativeProjVeroneseIso_inv_relativeProjToBase`. -/
@[simp]
theorem relativeProjVeroneseIso_inv_relativeProjToBase_assoc {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d] {Y : Scheme.{u}} (g : X ⟶ Y) :
    (relativeProjVeroneseIso A d).inv ≫ (A.obj.veronese d).relativeProjToBase ≫ g =
      A.obj.relativeProjToBase ≫ g := A.obj.relativeProjVeroneseIso_inv_relativeProjToBase_assoc d g

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
