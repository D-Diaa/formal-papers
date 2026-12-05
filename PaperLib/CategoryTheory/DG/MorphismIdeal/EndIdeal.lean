module

public import PaperLib.Algebra.DifferentialGraded.Ideal
public import PaperLib.CategoryTheory.DG.MorphismIdeal.Basic
public import TauCeti.CategoryTheory.DG.EndAlgebra

/-!
# Endomorphism Corner Ideals and the Single-Object Ideal Correspondence

This module constructs the differential graded endomorphism corner ideal
`TauCeti.DGMorphismIdeal.endIdeal` of a differential graded morphism ideal at an object `X` and
establishes the order isomorphism `TauCeti.DGSingleObj.dgMorphismIdealOrderIso` between
differential graded morphism ideals of a single-object differential graded category
`DGSingleObj hA` and differential graded two-sided ideals of the differential graded algebra `A`,
showing that acyclicity matches under this correspondence.

## Main declarations

- `TauCeti.DGMorphismIdeal.endIdeal`, `TauCeti.DGMorphismIdeal.mem_endIdeal_iff`,
  `TauCeti.DGMorphismIdeal.lof_mem_endIdeal_iff`, `TauCeti.DGMorphismIdeal.isDGIdeal_endIdeal`.
- `TauCeti.DGSingleObj.ofDGIdeal`, `TauCeti.DGSingleObj.mem_ofDGIdeal_hom`,
  `TauCeti.DGSingleObj.toDGIdeal`, `TauCeti.DGSingleObj.mem_toDGIdeal_iff`,
  `TauCeti.DGSingleObj.isDGIdeal_toDGIdeal`, `TauCeti.DGSingleObj.dgHomEquiv_mem_toDGIdeal_iff`,
  `TauCeti.DGSingleObj.dgMorphismIdealOrderIso`,
  `TauCeti.DGSingleObj.isAcyclic_dgMorphismIdealOrderIso_symm_iff`.
-/

@[expose] public section

open DirectSum

universe v u

namespace TauCeti

/-! ### Endomorphism corner ideals and the single-object correspondence -/

namespace DGMorphismIdeal
section EndIdeal
variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
private lemma lof_apply_mem_iff (I : DGMorphismIdeal R C) (X : C) {p n : ℤ} (f : DGHom R p X X) :
    (lof R ℤ (fun k ↦ DGHom R k X X) p f) n ∈ I.hom X X n ↔ (p = n → f ∈ I.hom X X p) := by
  by_cases h : p = n
  · subst h; simp
  · rw [lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; simp [h]

private lemma decompose_dgEnd_eq_lof (X : C) (x : DGEnd R X) (p : ℤ) :
    (DirectSum.decompose (DGEnd.grading R X) x p : DGEnd R X) =
      lof R ℤ (fun k ↦ DGHom R k X X) p (x p) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
      DirectSum.add_apply, map_add]
  | of q f =>
    rw [← lof_eq_of R]; have hmem := DGEnd.lof_mem_grading f
    by_cases h : p = q
    · subst h
      rw [DirectSum.decompose_of_mem_same _ hmem, lof_eq_of, DirectSum.of_eq_same, lof_eq_of]
    · have happ : (lof R ℤ (fun k ↦ DGHom R k X X) q f) p = 0 := by
        rw [lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ h
      rw [DirectSum.decompose_of_mem_ne _ hmem (Ne.symm h), happ, map_zero]

/-- The **endomorphism corner ideal** `I.endIdeal X : TwoSidedIdeal (DGEnd R X)` of `I` at `X`. -/
noncomputable def endIdeal (I : DGMorphismIdeal R C) (X : C) : TwoSidedIdeal (DGEnd R X) :=
  TwoSidedIdeal.mk' {x : DGEnd R X | ∀ n : ℤ, x n ∈ I.hom X X n} (fun _ ↦ by simp)
    (fun hx hy n ↦ by rw [DirectSum.add_apply]; exact add_mem (hx n) (hy n))
    (fun {x} hx n ↦ by
      have hneg : (-x) n + x n = 0 := by
        rw [← DirectSum.add_apply, neg_add_cancel, DirectSum.zero_apply]
      rw [eq_neg_of_add_eq_zero_left hneg]; exact neg_mem (hx n))
    (fun {a b} hb ↦ by
      have hb_ind : ∀ y : DGEnd R X, (∀ n : ℤ, y n ∈ I.hom X X n) →
          ∀ n : ℤ, (a * y) n ∈ I.hom X X n := fun y hy ↦ by
        induction a using DirectSum.induction_on with
        | zero => intro n; simp
        | add a₁ a₂ ha₁ ha₂ =>
          intro n; rw [add_mul, DirectSum.add_apply]; exact add_mem (ha₁ n) (ha₂ n)
        | of q g =>
          classical
          have hsum : ∑ p ∈ y.support, lof R ℤ (fun k ↦ DGHom R k X X) p (y p) = y := by
            simpa only [lof_eq_of] using DirectSum.sum_support_of y
          rw [← lof_eq_of R, ← hsum, Finset.mul_sum]; intro n; rw [DirectSum.sum_apply]
          refine sum_mem fun p _ ↦ ?_
          rw [DGEnd.lof_mul_lof g (y p) rfl, I.lof_apply_mem_iff X]; rintro rfl; rw [Units.smul_def]
          exact (I.hom X X (p + q)).toAddSubgroup.zsmul_mem (I.dgComp_mem_right g rfl (hy p)) _
      exact hb_ind b hb)
    (fun {a b} ha ↦ by
      induction b using DirectSum.induction_on with
      | zero => intro n; simp
      | add b₁ b₂ hb₁ hb₂ =>
        intro n; rw [mul_add, DirectSum.add_apply]; exact add_mem (hb₁ n) (hb₂ n)
      | of p f =>
        classical
        have hsum : ∑ q ∈ a.support, lof R ℤ (fun k ↦ DGHom R k X X) q (a q) = a := by
          simpa only [lof_eq_of] using DirectSum.sum_support_of a
        rw [← lof_eq_of R, ← hsum, Finset.sum_mul]; intro n; rw [DirectSum.sum_apply]
        refine sum_mem fun q _ ↦ ?_
        rw [DGEnd.lof_mul_lof (a q) f rfl, I.lof_apply_mem_iff X]; rintro rfl; rw [Units.smul_def]
        exact (I.hom X X (p + q)).toAddSubgroup.zsmul_mem (I.dgComp_mem_left f rfl (ha q)) _)

/-- Membership in `I.endIdeal X` holds iff every homogeneous component lies in `I.hom X X n`. -/
@[grind =] theorem mem_endIdeal_iff (I : DGMorphismIdeal R C) (X : C) {x : DGEnd R X} :
    x ∈ I.endIdeal X ↔ ∀ n : ℤ, x n ∈ I.hom X X n := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- A homogeneous summand `lof p f` belongs to `I.endIdeal X` iff `f ∈ I.hom X X p`. -/
@[grind =] theorem lof_mem_endIdeal_iff (I : DGMorphismIdeal R C) (X : C) {p : ℤ}
    (f : DGHom R p X X) : lof R ℤ (fun k ↦ DGHom R k X X) p f ∈ I.endIdeal X ↔ f ∈ I.hom X X p := by
  rw [mem_endIdeal_iff]; refine ⟨fun h ↦ by simpa using h p, fun hf n ↦ ?_⟩
  rw [I.lof_apply_mem_iff X]; rintro rfl; exact hf

/-- `I.endIdeal X` is a differential graded two-sided ideal of `DGEnd R X`. -/
instance isDGIdeal_endIdeal (I : DGMorphismIdeal R C) (X : C) :
    IsDGIdeal (DGEnd.grading R X) (DGEnd.differential R X) (I.endIdeal X) where
  isHomogeneous p x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, mem_endIdeal_iff] at hx ⊢
    rw [decompose_dgEnd_eq_lof]; intro n; rw [I.lof_apply_mem_iff X]; rintro rfl; exact hx p
  map_mem x hx := by
    rw [mem_endIdeal_iff] at hx ⊢; classical
    have hsum : ∑ p ∈ x.support, lof R ℤ (fun k ↦ DGHom R k X X) p (x p) = x := by
      simpa only [lof_eq_of] using DirectSum.sum_support_of x
    rw [← hsum, map_sum]; intro n; rw [DirectSum.sum_apply]; refine sum_mem fun p _ ↦ ?_
    rw [DGEnd.differential_lof, I.lof_apply_mem_iff X]; rintro rfl
    exact I.dgDifferential_mem (hx p)
end EndIdeal

end DGMorphismIdeal

namespace DGSingleObj
variable {R A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
private lemma decompose_d_apply (hA : IsDGAlgebra 𝒜 d) (a : A) (p : ℤ) :
    (DirectSum.decompose 𝒜 (d a) (p + 1) : A) = d (DirectSum.decompose 𝒜 a p : A) := by
  classical
  have hsum : DirectSum.decompose 𝒜 (d a) (p + 1) = ∑ q ∈ (DirectSum.decompose 𝒜 a).support,
      DirectSum.decompose 𝒜 (d (DirectSum.decompose 𝒜 a q : A)) (p + 1) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
    rw [map_sum, DirectSum.decompose_sum, DirectSum.sum_apply]
  rw [hsum, Submodule.coe_sum]
  by_cases hp : p ∈ (DirectSum.decompose 𝒜 a).support
  · rw [Finset.sum_eq_single p]
    · exact DirectSum.decompose_of_mem_same 𝒜 (hA.map_mem (DirectSum.decompose 𝒜 a p).2)
    · intro q _ hqp
      exact DirectSum.decompose_of_mem_ne 𝒜 (hA.map_mem (DirectSum.decompose 𝒜 a q).2) (by omega)
    · intro hnot; exact False.elim (hnot hp)
  · have ha0 : DirectSum.decompose 𝒜 a p = 0 := by simpa [DFinsupp.mem_support_toFun] using hp
    rw [ha0, Submodule.coe_zero, map_zero]; refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqp : q ≠ p := fun h_eq ↦ hp (h_eq ▸ hq)
    exact DirectSum.decompose_of_mem_ne 𝒜 (hA.map_mem (DirectSum.decompose 𝒜 a q).2) (by omega)

/-- Differential graded morphism ideal on `DGSingleObj hA` associated to `J : TwoSidedIdeal A`. -/
noncomputable def ofDGIdeal (hA : IsDGAlgebra 𝒜 d) (J : TwoSidedIdeal A) [hJ : IsDGIdeal 𝒜 d J] :
    DGMorphismIdeal R (DGSingleObj hA) where
  hom X Y n := (J.asIdeal.restrictScalars R).comap
    ((𝒜 n).subtype.comp (dgHomEquiv X Y n).toLinearMap)
  dgDifferential_mem {X Y n f} hf := by
    change (dgHomEquiv X Y n f : A) ∈ J.asIdeal at hf
    change (dgHomEquiv X Y (n + 1) (dgDifferential R n f) : A) ∈ J.asIdeal
    rw [dgHomEquiv_dgDifferential]
    exact TwoSidedIdeal.mem_asIdeal.mpr (hJ.map_mem (TwoSidedIdeal.mem_asIdeal.mp hf))
  dgComp_mem_left {X Y Z _ q n} f {g} h hg := by
    change (dgHomEquiv Y Z q g : A) ∈ J.asIdeal at hg
    change (dgHomEquiv X Z n (dgComp R f g h) : A) ∈ J.asIdeal
    rw [dgHomEquiv_dgComp, Units.smul_def]
    exact J.asIdeal.toAddSubgroup.zsmul_mem
      (TwoSidedIdeal.mem_asIdeal.mpr (J.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hg))) _
  dgComp_mem_right {X Y Z p _ n f} g h hf := by
    change (dgHomEquiv X Y p f : A) ∈ J.asIdeal at hf
    change (dgHomEquiv X Z n (dgComp R f g h) : A) ∈ J.asIdeal
    rw [dgHomEquiv_dgComp, Units.smul_def]
    exact J.asIdeal.toAddSubgroup.zsmul_mem
      (TwoSidedIdeal.mem_asIdeal.mpr (J.mul_mem_left _ _ (TwoSidedIdeal.mem_asIdeal.mp hf))) _

/-- Membership in `ofDGIdeal hA J` holds iff the image under `dgHomEquiv` lies in `J`. -/
@[simp, grind =] theorem mem_ofDGIdeal_hom (hA : IsDGAlgebra 𝒜 d) (J : TwoSidedIdeal A)
    [IsDGIdeal 𝒜 d J] {X Y : DGSingleObj hA} {n : ℤ} {f : DGHom R n X Y} :
    f ∈ (ofDGIdeal hA J).hom X Y n ↔ (dgHomEquiv X Y n f : A) ∈ J := TwoSidedIdeal.mem_asIdeal

/-- Differential graded two-sided ideal of `A` transported from `I.endIdeal (star hA)`. -/
noncomputable def toDGIdeal (hA : IsDGAlgebra 𝒜 d) (I : DGMorphismIdeal R (DGSingleObj hA)) :
    TwoSidedIdeal A := (I.endIdeal (star hA)).comap (dgEndAlgEquiv hA).symm.toAlgHom.toRingHom

/-- Membership in `toDGIdeal hA I` holds iff `(dgEndAlgEquiv hA).symm a ∈ I.endIdeal (star hA)`. -/
@[simp, grind =] theorem mem_toDGIdeal_iff (hA : IsDGAlgebra 𝒜 d)
    (I : DGMorphismIdeal R (DGSingleObj hA)) {a : A} :
    a ∈ toDGIdeal hA I ↔ (dgEndAlgEquiv hA).symm a ∈ I.endIdeal (star hA) :=
  TwoSidedIdeal.mem_comap _

private lemma dgEndAlgEquiv_symm_eq_lof (hA : IsDGAlgebra 𝒜 d) (n : ℤ) (x : 𝒜 n) :
    (dgEndAlgEquiv hA).symm (x : A) = lof R ℤ (fun k ↦ DGHom R k (star hA) (star hA)) n
      ((dgHomEquiv (star hA) (star hA) n).symm x) :=
  (dgEndAlgEquiv hA).injective <| by
    rw [AlgEquiv.apply_symm_apply, dgEndAlgEquiv_lof, LinearEquiv.apply_symm_apply]

/-- `toDGIdeal hA I` is a differential graded two-sided ideal of `(A, 𝒜, d)`. -/
instance isDGIdeal_toDGIdeal (hA : IsDGAlgebra 𝒜 d) (I : DGMorphismIdeal R (DGSingleObj hA)) :
    IsDGIdeal 𝒜 d (toDGIdeal hA I) where
  isHomogeneous p a ha := by
    classical
    rw [TwoSidedIdeal.mem_asIdeal, mem_toDGIdeal_iff] at ha ⊢
    rw [dgEndAlgEquiv_symm_eq_lof hA p (DirectSum.decompose 𝒜 a p),
      I.lof_mem_endIdeal_iff (star hA)]
    have hsum : (dgEndAlgEquiv hA).symm a = ∑ q ∈ (DirectSum.decompose 𝒜 a).support,
        lof R ℤ (fun k ↦ DGHom R k (star hA) (star hA)) q
          ((dgHomEquiv (star hA) (star hA) q).symm (DirectSum.decompose 𝒜 a q)) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
      rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ dgEndAlgEquiv_symm_eq_lof hA q _
    have hap := (I.mem_endIdeal_iff (star hA)).mp ha p; rw [hsum, DirectSum.sum_apply] at hap
    by_cases hp : p ∈ (DirectSum.decompose 𝒜 a).support
    · have hsingle : ∑ q ∈ (DirectSum.decompose 𝒜 a).support,
          (lof R ℤ (fun k ↦ DGHom R k (star hA) (star hA)) q
            ((dgHomEquiv (star hA) (star hA) q).symm (DirectSum.decompose 𝒜 a q))) p =
          (dgHomEquiv (star hA) (star hA) p).symm (DirectSum.decompose 𝒜 a p) := by
        rw [Finset.sum_eq_single p]; · simp
        · intro q _ hqp; rw [lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp)
        · intro hnot; exact False.elim (hnot hp)
      rwa [hsingle] at hap
    · have hzero : DirectSum.decompose 𝒜 a p = 0 := by simpa [DFinsupp.mem_support_toFun] using hp
      rw [hzero, map_zero]; exact zero_mem _
  map_mem a ha := by
    rw [mem_toDGIdeal_iff] at ha ⊢
    have hcomm : (dgEndAlgEquiv hA).symm (d a) =
        DGEnd.differential R (star hA) ((dgEndAlgEquiv hA).symm a) :=
      (dgEndAlgEquiv hA).injective <| by
        rw [AlgEquiv.apply_symm_apply, dgEndAlgEquiv_differential, AlgEquiv.apply_symm_apply]
    rw [hcomm]; exact (I.isDGIdeal_endIdeal (star hA)).map_mem ha

/-- A morphism `f` lies in `I.hom X Y n` iff `dgHomEquiv X Y n f` lies in `toDGIdeal`. -/
theorem dgHomEquiv_mem_toDGIdeal_iff (hA : IsDGAlgebra 𝒜 d)
    (I : DGMorphismIdeal R (DGSingleObj hA)) {X Y : DGSingleObj hA} {n : ℤ} {f : DGHom R n X Y} :
    (dgHomEquiv X Y n f : A) ∈ toDGIdeal hA I ↔ f ∈ I.hom X Y n := by
  obtain rfl : X = star hA := Subsingleton.elim _ _
  obtain rfl : Y = star hA := Subsingleton.elim _ _
  rw [mem_toDGIdeal_iff, dgEndAlgEquiv_symm_eq_lof hA n (dgHomEquiv (star hA) (star hA) n f),
    LinearEquiv.symm_apply_apply, I.lof_mem_endIdeal_iff]

/-- Order isomorphism between differential graded morphism ideals of `DGSingleObj hA` and
differential graded two-sided ideals of `A`. -/
noncomputable def dgMorphismIdealOrderIso (hA : IsDGAlgebra 𝒜 d) :
    DGMorphismIdeal R (DGSingleObj hA) ≃o {J : TwoSidedIdeal A // IsDGIdeal 𝒜 d J} where
  toFun I := ⟨toDGIdeal hA I, isDGIdeal_toDGIdeal hA I⟩
  invFun J := @ofDGIdeal R A _ _ _ 𝒜 _ d hA J.1 J.2
  left_inv I := by
    rw [DGMorphismIdeal.eq_iff_forall_mem]; intro X Y n f
    let _ : IsDGIdeal 𝒜 d (toDGIdeal hA I) := isDGIdeal_toDGIdeal hA I
    rw [mem_ofDGIdeal_hom, dgHomEquiv_mem_toDGIdeal_iff]
  right_inv J := by
    let _ : IsDGIdeal 𝒜 d J.1 := J.2
    ext a; rw [Subtype.coe_mk, IsDGIdeal.mem_iff_decompose_mem (𝒜 := 𝒜) (d := d)
      (toDGIdeal hA (ofDGIdeal hA J.1)), IsDGIdeal.mem_iff_decompose_mem (𝒜 := 𝒜) (d := d) J.1]
    refine forall_congr' fun p ↦ ?_
    let f := (dgHomEquiv (star hA) (star hA) p).symm (DirectSum.decompose 𝒜 a p)
    have hf : (dgHomEquiv (star hA) (star hA) p f : A) = (DirectSum.decompose 𝒜 a p : A) := by
      simp [f]
    rw [← hf, dgHomEquiv_mem_toDGIdeal_iff, mem_ofDGIdeal_hom]
  map_rel_iff' {_ _} := by
    dsimp only [Equiv.coe_fn_mk]; rw [Subtype.mk_le_mk]
    refine ⟨fun h X Y n f hf ↦ ?_, fun h a ha ↦ ?_⟩
    · rw [← dgHomEquiv_mem_toDGIdeal_iff hA] at hf ⊢; exact h hf
    · rw [mem_toDGIdeal_iff, DGMorphismIdeal.mem_endIdeal_iff] at ha ⊢
      exact fun n ↦ h (star hA) (star hA) n (ha n)

/-- Underlying two-sided ideal of `dgMorphismIdealOrderIso hA I` is `toDGIdeal hA I`. -/
@[simp, grind =] theorem dgMorphismIdealOrderIso_apply_coe (hA : IsDGAlgebra 𝒜 d)
    (I : DGMorphismIdeal R (DGSingleObj hA)) :
    ((dgMorphismIdealOrderIso hA I : {J : TwoSidedIdeal A // IsDGIdeal 𝒜 d J}) :
      TwoSidedIdeal A) = toDGIdeal hA I := rfl

/-- Inverse of `dgMorphismIdealOrderIso hA` sends `J` to `ofDGIdeal hA J.1`. -/
@[simp, grind =] theorem dgMorphismIdealOrderIso_symm_apply (hA : IsDGAlgebra 𝒜 d)
    (J : {J : TwoSidedIdeal A // IsDGIdeal 𝒜 d J}) :
    (dgMorphismIdealOrderIso hA).symm J = @ofDGIdeal R A _ _ _ 𝒜 _ d hA J.1 J.2 := rfl

/-- Under `dgMorphismIdealOrderIso hA`, acyclicity of differential graded morphism ideals matches
`IsDGIdeal.IsAcyclic d` on differential graded two-sided ideals of `A`. -/
theorem isAcyclic_dgMorphismIdealOrderIso_symm_iff (hA : IsDGAlgebra 𝒜 d)
    (J : {J : TwoSidedIdeal A // IsDGIdeal 𝒜 d J}) :
    ((dgMorphismIdealOrderIso hA).symm J).IsAcyclic ↔ IsDGIdeal.IsAcyclic d J.1 := by
  classical
  let _ : IsDGIdeal 𝒜 d J.1 := J.2
  rw [dgMorphismIdealOrderIso_symm_apply,
    DGMorphismIdeal.isAcyclic_iff_forall_exists_dgDifferential_eq, IsDGIdeal.isAcyclic_iff]
  refine ⟨fun hac z hz hdz ↦ ?_, fun hac X Y p f hf hdf ↦ ?_⟩
  · have hex : ∀ n ∈ (DirectSum.decompose 𝒜 z).support,
        ∃ y ∈ J.1, d y = (DirectSum.decompose 𝒜 z n : A) := fun n _ ↦ by
      let fn : DGHom R (n - 1 + 1) (star hA) (star hA) :=
        (dgHomEquiv (star hA) (star hA) (n - 1 + 1)).symm ⟨(DirectSum.decompose 𝒜 z n : A),
          by simpa only [sub_add_cancel] using (DirectSum.decompose 𝒜 z n).2⟩
      have hfn_coe : (dgHomEquiv (star hA) (star hA) (n - 1 + 1) fn : A) =
          (DirectSum.decompose 𝒜 z n : A) := by simp [fn]
      have hfn_mem : fn ∈ (ofDGIdeal hA J.1).hom (star hA) (star hA) (n - 1 + 1) := by
        rw [mem_ofDGIdeal_hom, hfn_coe]
        exact IsDGIdeal.decompose_mem (𝒜 := 𝒜) (d := d) J.1 n hz
      have hdfn : dgDifferential R (n - 1 + 1) fn = 0 :=
        (dgHomEquiv (star hA) (star hA) (n - 1 + 1 + 1)).injective <| Subtype.ext <| by
          rw [dgHomEquiv_dgDifferential, hfn_coe, ← decompose_d_apply hA z n, hdz,
            DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero, map_zero,
            Submodule.coe_zero]
      obtain ⟨h, hh, hdh⟩ := hac (star hA) (star hA) (n - 1) hfn_mem hdfn
      exact ⟨(dgHomEquiv (star hA) (star hA) (n - 1) h : A),
        (mem_ofDGIdeal_hom hA J.1).mp hh, by rw [← dgHomEquiv_dgDifferential, hdh, hfn_coe]⟩
    choose y hy_mem hdy using fun n : (DirectSum.decompose 𝒜 z).support ↦ hex n.1 n.2
    refine ⟨∑ n : (DirectSum.decompose 𝒜 z).support, y n, TwoSidedIdeal.mem_asIdeal.mp
      (sum_mem fun n _ ↦ TwoSidedIdeal.mem_asIdeal.mpr (hy_mem n)), ?_⟩
    rw [map_sum]; conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 z]
    rw [← Finset.sum_attach (DirectSum.decompose 𝒜 z).support]
    exact Finset.sum_congr rfl fun n _ ↦ hdy n
  · obtain rfl : X = star hA := Subsingleton.elim _ _
    obtain rfl : Y = star hA := Subsingleton.elim _ _
    obtain ⟨y, hyJ, hdy⟩ := hac ((mem_ofDGIdeal_hom hA J.1).mp hf)
      (by rw [← dgHomEquiv_dgDifferential, hdf, map_zero, Submodule.coe_zero])
    let h := (dgHomEquiv (star hA) (star hA) p).symm (DirectSum.decompose 𝒜 y p)
    have hh_coe : (dgHomEquiv (star hA) (star hA) p h : A) = (DirectSum.decompose 𝒜 y p : A) := by
      simp [h]
    refine ⟨h, (mem_ofDGIdeal_hom hA J.1).mpr
      (by rw [hh_coe]; exact IsDGIdeal.decompose_mem (𝒜 := 𝒜) (d := d) J.1 p hyJ), ?_⟩
    apply (dgHomEquiv (star hA) (star hA) (p + 1)).injective; apply Subtype.ext
    rw [dgHomEquiv_dgDifferential, hh_coe, ← decompose_d_apply hA y p, hdy,
      DirectSum.decompose_of_mem_same 𝒜 (dgHomEquiv (star hA) (star hA) (p + 1) f).2]
end DGSingleObj

end TauCeti
