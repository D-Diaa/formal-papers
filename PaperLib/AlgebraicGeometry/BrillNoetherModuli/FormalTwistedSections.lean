module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveLift
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.TwoChartCurve
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Two-Chart Twisted Sections and Finite Projection to `ℙ¹_k`

This module implements the foundational algebraic infrastructure of Pillar 3 (algebraization
of the formal curve deformation `L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁` into a homogeneous
ideal of `k⟦t⟧[Z₀, …, Zᵣ]`):

1. **Finite projection to `ℙ¹_k`** (`finite_poly_chart_quotient`): when `U₀ ⊔ U₁ = ⊤` for a
   proper closed subscheme `i : X ↪ ℙʳ_k`, the morphism `p : X ⟶ ℙ¹_k` given by `(Z₀, Z₁)`
   is proper and affine, hence finite, so both affine chart rings `B₀ = k[Y]/I₀` and
   `B₁ = k[Y]/I₁` are finite modules over `k[T]` (via `T ↦ X 0`).
2. **Dehomogenization overlap identity** (`projChartOverlapEquiv_dehomogenize_one`,
   `projChartOverlapEquiv_dehomogenize_zero`) and inverse-limit reconstruction in `k⟦t⟧`
   (`existsUnique_powerSeries_of_compatible_artin`).
3. **Concrete 2-chart twisted Čech complex** (`twoChartCechDiff`, `twoChartTwistedH0`,
   `twoChartEval`, `twoChartTwistedH0_koszul_surj`) for any glued chart ideals `(J₀, J₁)` over
   any base ring `A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial PowerSeries
open scoped _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.AlgebraicGeometry.Moduli

open _root_.AlgebraicGeometry

universe u

/-! ### Section 1: Finite Projection to `ℙ¹_k` and Finite `k[T]`-Module Chart Rings -/

section FiniteProjection

/-- Canonical `R`-algebra equivalence `MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R`. -/
def mvPolyFinOneEquivPoly (R : Type u) [CommRing R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial R)))
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R))
    (by
      ext
      simp)
    (by
      ext j
      fin_cases j
      simp)

@[simp]
lemma mvPolyFinOneEquivPoly_X (R : Type u) [CommRing R] :
    mvPolyFinOneEquivPoly R (MvPolynomial.X 0) = Polynomial.X := by
  simp [mvPolyFinOneEquivPoly]

@[simp]
lemma mvPolyFinOneEquivPoly_symm_X (R : Type u) [CommRing R] :
    (mvPolyFinOneEquivPoly R).symm Polynomial.X = MvPolynomial.X 0 := by
  simp [mvPolyFinOneEquivPoly]

/-- When a proper closed immersion `i : X ↪ ℙʳ_k` (`r ≥ 1`) is covered by its first two
standard charts `U₀ ⊔ U₁ = ⊤`, the chart quotient rings `B₀ = k[Y]/I₀` and `B₁ = k[Y]/I₁`
are finite modules over `k[T]` via `T ↦ mk I_j (X 0)` (`j = 0, 1`). -/
theorem finite_poly_chart_quotient
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let I₀ := RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 0)
    let I₁ := RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 1)
    let φ₀ : Polynomial k →+* (MvPolynomial (Fin r) k ⧸ I₀) :=
      (Polynomial.aeval (Ideal.Quotient.mk I₀ (MvPolynomial.X 0))).toRingHom
    let φ₁ : Polynomial k →+* (MvPolynomial (Fin r) k ⧸ I₁) :=
      (Polynomial.aeval (Ideal.Quotient.mk I₁ (MvPolynomial.X 0))).toRingHom
    φ₀.Finite ∧ φ₁.Finite := by
  intro Sf I₀ I₁ φ₀ φ₁
  let L := Sf.lineBundle
  let s₂ : Fin 2 → Γ(L.obj, ⊤) := fun a => if a = 0 then Sf.sections 0 else Sf.sections 1
  have hs₂_gen : L.IsGeneratingSectionFamily s₂ := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    refine hcov.symm.le.trans (sup_le ?_ ?_)
    · exact le_iSup (fun a : Fin 2 => L.obj.nonvanishingLocus (s₂ a)) 0
    · exact le_iSup (fun a : Fin 2 => L.obj.nonvanishingLocus (s₂ a)) 1
  let p : X ⟶ projectiveSpace k 1 := L.toProjectiveSpace k s₂ hs₂_gen
  have hp_over : p ≫ (projectiveSpace k 1 ↘ Spec (.of k)) = X ↘ Spec (.of k) :=
    L.toProjectiveSpace_over s₂ hs₂_gen
  have hproper_comp : IsProper (p ≫ (projectiveSpace k 1 ↘ Spec (.of k))) := by
    rw [hp_over]
    infer_instance
  have hp_proper : IsProper p := IsProper.of_comp p (projectiveSpace k 1 ↘ Spec (.of k))
  have haff₀ : IsAffineOpen (L.obj.nonvanishingLocus (Sf.sections 0)) :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 0).1
  have haff₁ : IsAffineOpen (L.obj.nonvanishingLocus (Sf.sections 1)) :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 1).1
  have hp_aff : IsAffineHom p := by
    refine isAffineHom_of_forall_exists_isAffineOpen p fun y => ?_
    have hy : y ∈ ⨆ a : Fin 2, projectiveSpaceBasicOpen k 1 a := by
      rw [iSup_projectiveSpaceBasicOpen k 1]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨projectiveSpaceBasicOpen k 1 a, ha,
      isAffineOpen_projectiveSpaceBasicOpen k 1 a, ?_⟩
    rw [L.toProjectiveSpace_preimage_basicOpen s₂ hs₂_gen a]
    fin_cases a
    · exact haff₀
    · exact haff₁
  have hp_fin : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp_proper, hp_aff⟩
  have hchart_fin : ∀ (a : Fin 2) (j : Fin (r + 1)) (hja : s₂ a = Sf.sections j)
      (hother : s₂ (a.succAbove 0) = Sf.sections (j.succAbove 0)),
      let I := RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k L Sf.sections j)
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I (MvPolynomial.X 0))).toRingHom).Finite := by
    intro a j hja hother I
    let V := projectiveSpaceBasicOpen k 1 a
    let U := L.obj.nonvanishingLocus (s₂ a)
    have hpre : p ⁻¹ᵁ V = U := L.toProjectiveSpace_preimage_basicOpen s₂ hs₂_gen a
    have hres_fin : IsFinite (p.resLE V U hpre.ge) :=
      MorphismProperty.of_isPullback (P := @IsFinite)
        (p.isPullback_resLE_of_eq V hpre.symm).flip hp_fin
    have hspec_eq := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := k) s₂ hs₂_gen a
    have hU_aff : IsAffineOpen U := by
      rw [show U = L.obj.nonvanishingLocus (Sf.sections j) from congrArg _ hja]
      exact (surjective_projectiveSpaceChartHom_of_isClosedImmersion i j).1
    have htoSpec_iso : IsIso U.toSpecΓ := hU_aff.isoSpec_hom ▸ inferInstance
    have hSpecMap_fin : IsFinite
        (Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s₂ a))) := by
      have h1 : IsFinite (U.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s₂ a))) := by
        rw [← hspec_eq]
        infer_instance
      have h2 : Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s₂ a)) =
          inv U.toSpecΓ ≫ (U.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s₂ a))) := by
        simp
      rw [h2]
      infer_instance
    have hπ₂_fin : (InvertibleSheaf.projectiveSpaceChartHom k L s₂ a).Finite :=
      (IsFinite.SpecMap_iff _).mp hSpecMap_fin
    -- Compare with `Polynomial.aeval (mk I (X 0))` via `Γ(X, U) ≃ Γ(X, U_j) ≃ k[Y]/I`.
    let Uj := L.obj.nonvanishingLocus (Sf.sections j)
    let eU : Γ(X, U) ≃+* Γ(X, Uj) :=
      (X.presheaf.mapIso
        (eqToIso (congrArg L.obj.nonvanishingLocus hja)).op).symm.commRingCatIsoToRingEquiv
    have hsurj_j :
        Function.Surjective (InvertibleSheaf.projectiveSpaceChartHom k L Sf.sections j) :=
      (surjective_projectiveSpaceChartHom_of_isClosedImmersion i j).2
    let eQ : (MvPolynomial (Fin r) k ⧸ I) ≃+* Γ(X, Uj) :=
      RingHom.quotientKerEquivOfSurjective hsurj_j
    let ePoly : Polynomial k ≃+* MvPolynomial (Fin 1) k :=
      (mvPolyFinOneEquivPoly k).symm.toRingEquiv
    have hcomp :
        ((Polynomial.aeval (Ideal.Quotient.mk I (MvPolynomial.X 0))).toRingHom :
            Polynomial k →+* MvPolynomial (Fin r) k ⧸ I) =
        (eQ.symm.toRingHom.comp eU.toRingHom).comp
          ((InvertibleSheaf.projectiveSpaceChartHom k L s₂ a).comp ePoly.toRingHom) := by
      apply Polynomial.ringHom_ext
      · intro c
        apply eQ.injective
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, RingEquiv.toRingHom_eq_coe,
          RingEquiv.apply_symm_apply]
        have hC_symm : ePoly (Polynomial.C c) = MvPolynomial.C c := by
          change (mvPolyFinOneEquivPoly k).symm (algebraMap k (Polynomial k) c) =
            algebraMap k (MvPolynomial (Fin 1) k) c
          exact (mvPolyFinOneEquivPoly k).symm.commutes c
        rw [hC_symm, InvertibleSheaf.projectiveSpaceChartHom_C]
        have hQ_C : eQ (c • (1 : MvPolynomial (Fin r) k ⧸ I)) =
            (X.baseRingToStructurePresheaf k).app (op Uj) c := by
          have h1 : c • (1 : MvPolynomial (Fin r) k ⧸ I) =
              Ideal.Quotient.mk I (MvPolynomial.C c) := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [h1]
          change InvertibleSheaf.projectiveSpaceChartHom k L Sf.sections j (MvPolynomial.C c) = _
          exact InvertibleSheaf.projectiveSpaceChartHom_C L Sf.sections j c
        rw [hQ_C]
        change _ = (X.presheaf.map (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op)
          ((X.baseRingToStructurePresheaf k).app (op U) c)
        simpa [CommRingCat.comp_apply] using
          ConcreteCategory.congr_hom
            ((X.baseRingToStructurePresheaf k).naturality
              (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op) c
      · apply eQ.injective
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X, RingEquiv.toRingHom_eq_coe, RingEquiv.apply_symm_apply]
        have hX_symm : ePoly Polynomial.X = MvPolynomial.X 0 := mvPolyFinOneEquivPoly_symm_X k
        rw [hX_symm, InvertibleSheaf.projectiveSpaceChartHom_X]
        change InvertibleSheaf.projectiveSpaceChartHom k L Sf.sections j (MvPolynomial.X 0) = _
        rw [InvertibleSheaf.projectiveSpaceChartHom_X]
        refine (L.eq_sectionRatio_of_smul_eq (Sf.sections j) (Sf.sections (j.succAbove 0))
          le_rfl ?_).symm
        have hsm := L.sectionRatio_smul (s₂ a) (s₂ (a.succAbove 0)) le_rfl
        have hmap := congrArg (L.obj.presheaf.map
          (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op) hsm
        rw [Scheme.Modules.map_smul] at hmap
        have hres_top : ∀ s : Γ(L.obj, ⊤),
            L.obj.presheaf.map (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op
              (L.obj.presheaf.map U.leTop.op s) = L.obj.presheaf.map Uj.leTop.op s := fun s => by
          rw [← L.obj.presheaf.map_comp_apply, ← op_comp]
          rfl
        rw [hres_top, hres_top] at hmap
        exact (congrArg (fun x => eU (L.sectionRatio (s₂ a) (s₂ (a.succAbove 0)) le_rfl) •
            L.obj.presheaf.map Uj.leTop.op x) hja.symm).trans
          (hmap.trans (congrArg (L.obj.presheaf.map Uj.leTop.op) hother))
    rw [hcomp]
    have h1 : ((InvertibleSheaf.projectiveSpaceChartHom k L s₂ a).comp ePoly.toRingHom).Finite :=
      RingHom.finite_respectsIso.2 _ ePoly hπ₂_fin
    exact RingHom.finite_respectsIso.1 _ (eU.trans eQ.symm) h1
  refine ⟨?_, ?_⟩
  · have h0 : s₂ (0 : Fin 2) = Sf.sections 0 := rfl
    have h1 : s₂ ((0 : Fin 2).succAbove 0) = Sf.sections ((0 : Fin (r + 1)).succAbove 0) := by
      have ha : (0 : Fin 2).succAbove 0 = 1 := rfl
      have hj : (0 : Fin (r + 1)).succAbove (0 : Fin r) = 1 := by
        apply Fin.ext
        simp [Fin.succAbove]
      rw [ha, hj]
      rfl
    exact hchart_fin 0 0 h0 h1
  · have h0 : s₂ (1 : Fin 2) = Sf.sections 1 := rfl
    have h1 : s₂ ((1 : Fin 2).succAbove 0) = Sf.sections ((1 : Fin (r + 1)).succAbove 0) := by
      have ha : (1 : Fin 2).succAbove 0 = 0 := rfl
      have hj : (1 : Fin (r + 1)).succAbove (0 : Fin r) = 0 := by
        apply Fin.ext
        simp [Fin.succAbove]
      rw [ha, hj]
      rfl
    exact hchart_fin 1 1 h0 h1

end FiniteProjection

/-! ### Section 2: Dehomogenization Overlap Identity and Inverse-Limit Power Series -/

section DehomogenizeOverlap

variable {R : Type u} [CommRing R] {r : ℕ} [NeZero r]

/-- For `r ≥ 1`, `0.succAbove 0 = 1` in `Fin (r + 1)`. -/
lemma zero_succAbove_zero : (0 : Fin (r + 1)).succAbove (0 : Fin r) = 1 := by
  apply Fin.ext
  simp [Fin.succAbove]

/-- For `r ≥ 1`, `1.succAbove 0 = 0` in `Fin (r + 1)`. -/
lemma one_succAbove_zero : (1 : Fin (r + 1)).succAbove (0 : Fin r) = 0 := by
  apply Fin.ext
  simp [Fin.succAbove]

/-- For `r ≥ 1` and `j ≠ 0` in `Fin r`, `1.succAbove j = 0.succAbove j`. -/
lemma one_succAbove_eq_zero_succAbove {j : Fin r} (hj : j ≠ 0) :
    (1 : Fin (r + 1)).succAbove j = (0 : Fin (r + 1)).succAbove j := by
  apply Fin.ext
  have h1v : (1 : Fin (r + 1)).val = 1 :=
    Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne r)))
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
  have hnotlt : ¬ (j.castSucc < (1 : Fin (r + 1))) := by
    change ¬ (j.val < (1 : Fin (r + 1)).val); omega
  simp [Fin.succAbove, hnotlt]

/-- **Dehomogenization overlap formula (chart 1 to chart 0)**: for every homogeneous polynomial `F`
of degree `m` in `R[Z₀, …, Zᵣ]`, dehomogenizing at `Z₀ = 1` and `Z₁ = 1` are related on
`Localization.Away (X 0)` by
`loc (dehomogenize 0 F) = loc (X 0) ^ m * projChartOverlapEquiv R r (loc (dehomogenize 1 F))`. -/
theorem projChartOverlapEquiv_dehomogenize_one {m : ℕ} {F : MvPolynomial (Fin (r + 1)) R}
    (hF : F.IsHomogeneous m) :
    let P := MvPolynomial (Fin r) R
    let L := Localization.Away (MvPolynomial.X (0 : Fin r) : P)
    let loc : P →+* L := algebraMap P L
    loc (TauCeti.dehomogenize 0 F) =
      loc (MvPolynomial.X 0) ^ m *
        projChartOverlapEquiv R r (loc (TauCeti.dehomogenize 1 F)) := by
  classical
  intro P L loc
  have hmono : ∀ (s : Fin (r + 1) →₀ ℕ) (c : R), s.degree = m →
      loc (TauCeti.dehomogenize 0 (MvPolynomial.monomial s c)) =
        loc (MvPolynomial.X 0) ^ m *
          projChartOverlapEquiv R r (loc (TauCeti.dehomogenize 1 (MvPolynomial.monomial s c))) := by
    intro s c hs
    have hx0_mul :
        loc (MvPolynomial.X 0) * IsLocalization.Away.invSelf (MvPolynomial.X 0 : P) = 1 :=
      IsLocalization.Away.mul_invSelf (MvPolynomial.X 0 : P)
    let u : L := loc (MvPolynomial.X 0)
    let v : L := IsLocalization.Away.invSelf (MvPolynomial.X 0 : P)
    have huv : u * v = 1 := hx0_mul
    have hφ0 : projChartOverlapEquiv R r (loc (MvPolynomial.X 0)) = v := by
      rw [projChartOverlapEquiv_algebraMap, projChartOverlapBaseHom_X_zero]
    have hφj : ∀ j : Fin r, j ≠ 0 →
        projChartOverlapEquiv R r (loc (MvPolynomial.X j)) = loc (MvPolynomial.X j) * v :=
      fun j hj => by
        rw [projChartOverlapEquiv_algebraMap, projChartOverlapBaseHom_X_ne_zero R r hj]
    have hsum_deg :
        m = s 0 + s 1 +
          ∑ j ∈ Finset.univ.erase (0 : Fin r), s ((0 : Fin (r + 1)).succAbove j) := by
      rw [← hs, Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ (0 : Fin (r + 1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r)), zero_succAbove_zero]
      ring
    have hfun : ∀ (f : Fin r → ℕ) (x : Fin r), (Finsupp.equivFunOnFinite.symm f) x = f x :=
      fun _ _ => rfl
    have hLHS : loc (TauCeti.dehomogenize 0 (MvPolynomial.monomial s c)) =
        loc (MvPolynomial.C c) * u ^ (s 1) *
          ∏ j ∈ Finset.univ.erase (0 : Fin r),
            loc (MvPolynomial.X j) ^ s ((0 : Fin (r + 1)).succAbove j) := by
      rw [TauCeti.dehomogenize_monomial, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (by simp), map_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin r))]
      simp only [hfun, Function.comp_apply, map_pow, zero_succAbove_zero]
      rw [mul_assoc]
    have hRHS_in : projChartOverlapEquiv R r
          (loc (TauCeti.dehomogenize 1 (MvPolynomial.monomial s c))) =
        loc (MvPolynomial.C c) * v ^ (s 0) *
          ∏ j ∈ Finset.univ.erase (0 : Fin r),
            (loc (MvPolynomial.X j) * v) ^ s ((0 : Fin (r + 1)).succAbove j) := by
      rw [TauCeti.dehomogenize_monomial, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (by simp), map_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin r)), map_mul, map_mul, map_prod]
      have hC : projChartOverlapEquiv R r (loc (MvPolynomial.C c)) = loc (MvPolynomial.C c) := by
        change projChartOverlapEquiv R r (algebraMap R L c) = algebraMap R L c
        exact (projChartOverlapEquiv R r).commutes c
      rw [hC, mul_assoc]
      congr 1
      simp only [hfun, Function.comp_apply, map_pow, one_succAbove_zero, hφ0]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      rw [hφj j hj0, one_succAbove_eq_zero_succAbove hj0]
    rw [hLHS, hRHS_in]
    have hprod_split :
        ∏ j ∈ Finset.univ.erase (0 : Fin r),
            (loc (MvPolynomial.X j) * v) ^ s ((0 : Fin (r + 1)).succAbove j) =
        (∏ j ∈ Finset.univ.erase (0 : Fin r),
            loc (MvPolynomial.X j) ^ s ((0 : Fin (r + 1)).succAbove j)) *
          v ^ (∑ j ∈ Finset.univ.erase (0 : Fin r), s ((0 : Fin (r + 1)).succAbove j)) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_split]
    let S := ∑ j ∈ Finset.univ.erase (0 : Fin r), s ((0 : Fin (r + 1)).succAbove j)
    let P_rest := ∏ j ∈ Finset.univ.erase (0 : Fin r),
      loc (MvPolynomial.X j) ^ s ((0 : Fin (r + 1)).succAbove j)
    change loc (MvPolynomial.C c) * u ^ s 1 * P_rest =
      u ^ m * (loc (MvPolynomial.C c) * v ^ s 0 * (P_rest * v ^ S))
    have hm' : u ^ m = u ^ s 0 * u ^ s 1 * u ^ S := by
      rw [hsum_deg, pow_add, pow_add]
    rw [hm']
    have hcancel₀ : u ^ s 0 * v ^ s 0 = 1 := by rw [← mul_pow, huv, one_pow]
    have hcancelS : u ^ S * v ^ S = 1 := by rw [← mul_pow, huv, one_pow]
    calc loc (MvPolynomial.C c) * u ^ s 1 * P_rest
        = (u ^ s 0 * v ^ s 0) * (u ^ S * v ^ S) * (loc (MvPolynomial.C c) * u ^ s 1 * P_rest) := by
            rw [hcancel₀, hcancelS, one_mul, one_mul]
      _ = u ^ s 0 * u ^ s 1 * u ^ S * (loc (MvPolynomial.C c) * v ^ s 0 * (P_rest * v ^ S)) := by
            ring
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_deg : s.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp hs)
  exact hmono s (F.coeff s) hs_deg

/-- Symmetric form of `projChartOverlapEquiv_dehomogenize_one` (chart 0 to chart 1). -/
theorem projChartOverlapEquiv_dehomogenize_zero {m : ℕ} {F : MvPolynomial (Fin (r + 1)) R}
    (hF : F.IsHomogeneous m) :
    let P := MvPolynomial (Fin r) R
    let L := Localization.Away (MvPolynomial.X (0 : Fin r) : P)
    let loc : P →+* L := algebraMap P L
    loc (TauCeti.dehomogenize 1 F) =
      loc (MvPolynomial.X 0) ^ m *
        projChartOverlapEquiv R r (loc (TauCeti.dehomogenize 0 F)) := by
  intro P L loc
  have h1 := projChartOverlapEquiv_dehomogenize_one hF
  have h2 := congrArg (projChartOverlapEquiv R r) h1
  have hX0 : projChartOverlapEquiv R r (loc (MvPolynomial.X 0)) =
      IsLocalization.Away.invSelf (MvPolynomial.X 0 : P) := by
    rw [projChartOverlapEquiv_algebraMap, projChartOverlapBaseHom_X_zero]
  rw [map_mul, map_pow, projChartOverlapEquiv_apply_apply, hX0] at h2
  have h3 := congrArg (loc (MvPolynomial.X 0) ^ m * ·) h2
  rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul] at h3
  exact h3.symm

/-- **Inverse-limit reconstruction in `k⟦t⟧`**: any compatible sequence `(c_n) ∈ ∏_n A_n`
with `artinProj k n (c (n + 1)) = c n` arises from a unique formal power series `a ∈ k⟦t⟧`. -/
theorem existsUnique_powerSeries_of_compatible_artin {k : Type u} [Field k]
    (c : (n : ℕ) → ArtinRing k n) (hcompat : ∀ n, artinProj k n (c (n + 1)) = c n) :
    ∃! a : PowerSeries k, ∀ n, Ideal.Quotient.mk _ a = c n := by
  choose rep hrep using fun n => Ideal.Quotient.mk_surjective (c n)
  have hcoeff_step :
      ∀ n j, j ≤ n → PowerSeries.coeff j (rep (n + 1)) = PowerSeries.coeff j (rep n) := by
    intro n j hjn
    have hq :
        Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}) (rep (n + 1)) =
          Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}) (rep n) := by
      rw [hrep n, ← hcompat n, ← hrep (n + 1), artinProj_mk]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hq
    have h0 := hq j (Nat.lt_succ_of_le hjn)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hcoeff_le :
      ∀ {j n}, j ≤ n → PowerSeries.coeff j (rep n) = PowerSeries.coeff j (rep j) := by
    intro j n hjn
    induction n with
    | zero =>
      have hj0 : j = 0 := Nat.le_zero.mp hjn
      subst hj0; rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
      · rfl
      · exact (hcoeff_step m j (Nat.lt_succ_iff.mp hlt)).trans (ih (Nat.lt_succ_iff.mp hlt))
  let a : PowerSeries k := PowerSeries.mk fun j => PowerSeries.coeff j (rep j)
  refine ⟨a, fun n => ?_, fun b hb => ?_⟩
  · rw [← hrep n, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, PowerSeries.coeff_mk, hcoeff_le (Nat.lt_succ_iff.mp hj), sub_self]
  · ext j
    have hq : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (j + 1)}) b =
        Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (j + 1)}) (rep j) := by
      rw [hb j, hrep j]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hq
    have h0 := hq j (Nat.lt_succ_self j)
    rw [map_sub, sub_eq_zero] at h0
    simpa [a] using h0

end DehomogenizeOverlap

/-! ### Section 3: Concrete Two-Chart Twisted Čech Complex over Any Base Ring -/

section ConcreteTwoChart

variable {A : Type u} [CommRing A] {r : ℕ} [NeZero r]

/-- The affine chart-0 ring `A[Y₀, …, Y_{r-1}] ⧸ J₀`. -/
abbrev ChartQuot (J : Ideal (MvPolynomial (Fin r) A)) : Type u :=
  MvPolynomial (Fin r) A ⧸ J

/-- The overlap quotient `A[Y₀, …, Y_{r-1}]_{Y₀} ⧸ J · A[Y]_{Y₀}`. -/
abbrev ChartOverlapQuot (J : Ideal (MvPolynomial (Fin r) A)) : Type u :=
  Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A) ⧸
    J.map (algebraMap (MvPolynomial (Fin r) A)
      (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))

/-- Canonical localization algebra homomorphism `ChartQuot J →ₐ[A] ChartOverlapQuot J`. -/
def chartLocHom (J : Ideal (MvPolynomial (Fin r) A)) :
    ChartQuot J →ₐ[A] ChartOverlapQuot J :=
  Ideal.quotientMapₐ
    (J.map (algebraMap (MvPolynomial (Fin r) A)
      (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (IsScalarTower.toAlgHom A (MvPolynomial (Fin r) A)
      (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))
    Ideal.le_comap_map

@[simp]
lemma chartLocHom_mk (J : Ideal (MvPolynomial (Fin r) A)) (f : MvPolynomial (Fin r) A) :
    chartLocHom J (Ideal.Quotient.mk J f) =
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin r) A)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)) f) := rfl

/-- `ChartOverlapQuot J` is the localization of `ChartQuot J` away from `mk J (X 0)`. -/
lemma isLocalization_away_chartOverlapQuot (J : Ideal (MvPolynomial (Fin r) A)) :
    let _ : Algebra (ChartQuot J) (ChartOverlapQuot J) := (chartLocHom J).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk J (MvPolynomial.X 0 : MvPolynomial (Fin r) A))
      (ChartOverlapQuot J) := by
  let _ : Algebra (ChartQuot J) (ChartOverlapQuot J) := (chartLocHom J).toRingHom.toAlgebra
  let P := MvPolynomial (Fin r) A
  let x₀ : P := MvPolynomial.X 0
  let L := Localization.Away x₀
  let loc : P →+* L := algebraMap P L
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, d, rfl⟩
    change IsUnit (chartLocHom J (Ideal.Quotient.mk J x₀ ^ d))
    rw [map_pow, chartLocHom_mk]
    exact ((IsLocalization.Away.algebraMap_isUnit x₀).map (Ideal.Quotient.mk _)).pow d
  · intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨p, ⟨_, d, rfl⟩⟩, hw⟩ := IsLocalization.surj (Submonoid.powers x₀) w
    dsimp only at hw
    refine ⟨⟨Ideal.Quotient.mk J p, ⟨_, d, rfl⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ w * chartLocHom J (Ideal.Quotient.mk J x₀ ^ d) =
      chartLocHom J (Ideal.Quotient.mk J p)
    rw [map_pow, chartLocHom_mk, chartLocHom_mk, ← map_pow, ← map_mul, ← map_pow, hw]
  · intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk _ (loc p) = Ideal.Quotient.mk _ (loc q) at hab
    rw [Ideal.Quotient.eq, ← map_sub] at hab
    obtain ⟨⟨c, hc⟩, d, hcd⟩ := locNormalSection_rep J x₀ ⟨loc (p - q), hab⟩
    have hmul : loc (x₀ ^ d * (p - q)) = loc c := by
      have h1 := congrArg (loc x₀ ^ d * ·) hcd
      dsimp only at h1
      rw [map_mul, map_pow, h1, mul_comm (loc c), ← mul_assoc, ← mul_pow,
        IsLocalization.Away.mul_invSelf x₀, one_pow, one_mul]
    obtain ⟨⟨_, e, rfl⟩, he⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers x₀) L).mp hmul
    dsimp only at he
    refine ⟨⟨Ideal.Quotient.mk J (MvPolynomial.X 0) ^ (e + d), ⟨e + d, rfl⟩⟩, ?_⟩
    change Ideal.Quotient.mk J x₀ ^ (e + d) * Ideal.Quotient.mk J p =
      Ideal.Quotient.mk J x₀ ^ (e + d) * Ideal.Quotient.mk J q
    rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq]
    have hsub : x₀ ^ (e + d) * p - x₀ ^ (e + d) * q = x₀ ^ e * c := by
      rw [← mul_sub, pow_add, mul_assoc]
      exact he
    rw [hsub]
    exact J.mul_mem_left _ hc

/-- Overlap `A`-algebra equivalence `ChartOverlapQuot J₀ ≃ₐ[A] ChartOverlapQuot J₁` induced
by `projChartOverlapEquiv A r` when the localized ideals glue. -/
def chartOverlapEquiv {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))) :
    ChartOverlapQuot J₀ ≃ₐ[A] ChartOverlapQuot J₁ :=
  Ideal.quotientEquivAlg _ _ (projChartOverlapEquiv A r) hglue.symm

@[simp]
lemma chartOverlapEquiv_mk {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (w : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)) :
    chartOverlapEquiv hglue (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk _ (projChartOverlapEquiv A r w) := rfl

@[simp]
lemma chartOverlapEquiv_symm_mk {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (w : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)) :
    (chartOverlapEquiv hglue).symm (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk _ (projChartOverlapEquiv A r w) := by
  change Ideal.Quotient.mk _ ((projChartOverlapEquiv A r).symm w) = _
  rw [projChartOverlapEquiv_symm]

/-- Concrete 2-chart degree-`m` Čech differential
`δ_m (a, b) = loc₀(a) - (loc₀ y₀)^m * φ⁻¹(loc₁(b))`. -/
def twoChartCechDiff {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) :
    (ChartQuot J₀ × ChartQuot J₁) →ₗ[A] ChartOverlapQuot J₀ where
  toFun p :=
    chartLocHom J₀ p.1 -
      (chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0))) ^ m *
        (chartOverlapEquiv hglue).symm (chartLocHom J₁ p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_sub,
      mul_smul_comm]

@[simp]
lemma twoChartCechDiff_apply {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) (a : ChartQuot J₀) (b : ChartQuot J₁) :
    twoChartCechDiff hglue m (a, b) =
      chartLocHom J₀ a -
        (chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0))) ^ m *
          (chartOverlapEquiv hglue).symm (chartLocHom J₁ b) := rfl

/-- The `A`-module `H⁰(m) = ker(twoChartCechDiff hglue m)` of degree-`m` twisted sections. -/
abbrev TwoChartTwistedH0 {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) : Type u :=
  LinearMap.ker (twoChartCechDiff hglue m)

/-- Evaluation of degree-`m` homogeneous polynomials in `A[Z₀, …, Zᵣ]` on the two charts into
`TwoChartTwistedH0 hglue m`. -/
def twoChartEval {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A m →ₗ[A] TwoChartTwistedH0 hglue m where
  toFun F :=
    ⟨(Ideal.Quotient.mk J₀ (TauCeti.dehomogenize 0 F.1),
      Ideal.Quotient.mk J₁ (TauCeti.dehomogenize 1 F.1)), by
      have hF : F.1.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule m F.1).mp F.2
      rw [LinearMap.mem_ker, twoChartCechDiff_apply, chartLocHom_mk, chartLocHom_mk,
        chartLocHom_mk, chartOverlapEquiv_symm_mk, ← map_pow, ← map_mul,
        ← projChartOverlapEquiv_dehomogenize_one hF, sub_self]⟩
  map_add' F G := by
    apply Subtype.ext
    ext <;> simp [map_add]
  map_smul' c F := by
    apply Subtype.ext
    apply Prod.ext <;>
      (change Ideal.Quotient.mk _ (TauCeti.dehomogenize _ (c • F.1)) =
          c • Ideal.Quotient.mk _ (TauCeti.dehomogenize _ F.1);
       rw [MvPolynomial.smul_eq_C_mul, map_mul,
         show TauCeti.dehomogenize _ (MvPolynomial.C c) = MvPolynomial.C c from
           (TauCeti.dehomogenize _).commutes c,
         map_mul, Algebra.smul_def];
       rfl)

@[simp]
lemma twoChartEval_apply_val {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) (F : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A m) :
    (twoChartEval hglue m F).1 =
      (Ideal.Quotient.mk J₀ (TauCeti.dehomogenize 0 F.1),
       Ideal.Quotient.mk J₁ (TauCeti.dehomogenize 1 F.1)) := rfl

/-- Symmetric overlap relation for `s ∈ TwoChartTwistedH0 hglue m` on chart 1. -/
lemma twoChartTwistedH0_chart1_eq {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    {m : ℕ} (s : TwoChartTwistedH0 hglue m) :
    chartLocHom J₁ s.1.2 =
      (chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0))) ^ m *
        chartOverlapEquiv hglue (chartLocHom J₀ s.1.1) := by
  have h0 : chartLocHom J₀ s.1.1 =
      (chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0))) ^ m *
        (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp s.2)
  have h1 := congrArg (chartOverlapEquiv hglue) h0
  rw [map_mul, map_pow, AlgEquiv.apply_symm_apply] at h1
  have hinv :
      chartOverlapEquiv hglue (chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0))) *
        chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0)) = 1 := by
    rw [chartLocHom_mk, chartLocHom_mk, chartOverlapEquiv_mk,
      projChartOverlapEquiv_algebraMap, projChartOverlapBaseHom_X_zero, ← map_mul,
      mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h2 := congrArg ((chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0))) ^ m * ·) h1
  rw [← mul_assoc, ← mul_pow, mul_comm (chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0))),
    hinv, one_pow, one_mul] at h2
  exact h2.symm

/-- Multiplication by `Z₀` on twisted sections `H⁰(m) → H⁰(m + 1)`. -/
def twoChartMulZ0 {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) :
    TwoChartTwistedH0 hglue m →ₗ[A] TwoChartTwistedH0 hglue (m + 1) where
  toFun s :=
    ⟨(s.1.1, Ideal.Quotient.mk J₁ (MvPolynomial.X 0) * s.1.2), by
      let ly₀ := chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0))
      let u := (chartOverlapEquiv hglue).symm
        (chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0)))
      have hu : u = Ideal.Quotient.mk _
          (IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin r) A)) := by
        dsimp only [u]
        rw [chartLocHom_mk, chartOverlapEquiv_symm_mk, projChartOverlapEquiv_algebraMap,
          projChartOverlapBaseHom_X_zero]
      have hmul1 : ly₀ * u = 1 := by
        rw [hu]
        dsimp only [ly₀]
        rw [chartLocHom_mk, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [LinearMap.mem_ker, twoChartCechDiff_apply, map_mul, map_mul]
      change chartLocHom J₀ s.1.1 -
        ly₀ ^ (m + 1) * (u * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2)) = 0
      rw [pow_succ, mul_assoc, ← mul_assoc ly₀, hmul1, one_mul]
      exact LinearMap.mem_ker.mp s.2⟩
  map_add' s t := by apply Subtype.ext; ext <;> simp [mul_add]
  map_smul' c s := by apply Subtype.ext; ext <;> simp

/-- Multiplication by `Z₁` on twisted sections `H⁰(m) → H⁰(m + 1)`. -/
def twoChartMulZ1 {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) :
    TwoChartTwistedH0 hglue m →ₗ[A] TwoChartTwistedH0 hglue (m + 1) where
  toFun s :=
    ⟨(Ideal.Quotient.mk J₀ (MvPolynomial.X 0) * s.1.1, s.1.2), by
      rw [LinearMap.mem_ker, twoChartCechDiff_apply, map_mul, pow_succ', mul_assoc, ← mul_sub]
      have hs := LinearMap.mem_ker.mp s.2
      rw [twoChartCechDiff_apply] at hs
      rw [hs, mul_zero]⟩
  map_add' s t := by apply Subtype.ext; ext <;> simp [mul_add]
  map_smul' c s := by apply Subtype.ext; ext <;> simp

@[simp]
lemma twoChartMulZ0_val {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) (s : TwoChartTwistedH0 hglue m) :
    (twoChartMulZ0 hglue m s).1 = (s.1.1, Ideal.Quotient.mk J₁ (MvPolynomial.X 0) * s.1.2) := rfl

@[simp]
lemma twoChartMulZ1_val {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m : ℕ) (s : TwoChartTwistedH0 hglue m) :
    (twoChartMulZ1 hglue m s).1 = (Ideal.Quotient.mk J₀ (MvPolynomial.X 0) * s.1.1, s.1.2) := rfl

lemma twoChartEval_mul_X_zero {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    {m : ℕ} (F : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A m) :
    twoChartEval hglue (m + 1)
        ⟨MvPolynomial.X 0 * F.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule, add_comm m 1]
          exact (MvPolynomial.isHomogeneous_X A (0 : Fin (r + 1))).mul
            ((MvPolynomial.mem_homogeneousSubmodule m F.1).mp F.2)⟩ =
      twoChartMulZ0 hglue m (twoChartEval hglue m F) := by
  apply Subtype.ext
  apply Prod.ext
  · change Ideal.Quotient.mk J₀ (TauCeti.dehomogenize 0 (MvPolynomial.X 0 * F.1)) = _
    simp [TauCeti.dehomogenize_X]
  · change Ideal.Quotient.mk J₁ (TauCeti.dehomogenize 1 (MvPolynomial.X 0 * F.1)) = _
    have hX : TauCeti.dehomogenize (R := A) (1 : Fin (r + 1)) (MvPolynomial.X (0 : Fin (r + 1))) =
        MvPolynomial.X (0 : Fin r) := by
      rw [← one_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
    rw [map_mul, hX, map_mul]
    rfl

lemma twoChartEval_mul_X_one {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    {m : ℕ} (F : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A m) :
    twoChartEval hglue (m + 1)
        ⟨MvPolynomial.X 1 * F.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule, add_comm m 1]
          exact (MvPolynomial.isHomogeneous_X A (1 : Fin (r + 1))).mul
            ((MvPolynomial.mem_homogeneousSubmodule m F.1).mp F.2)⟩ =
      twoChartMulZ1 hglue m (twoChartEval hglue m F) := by
  apply Subtype.ext
  apply Prod.ext
  · change Ideal.Quotient.mk J₀ (TauCeti.dehomogenize 0 (MvPolynomial.X 1 * F.1)) = _
    have hX : TauCeti.dehomogenize (R := A) (0 : Fin (r + 1)) (MvPolynomial.X (1 : Fin (r + 1))) =
        MvPolynomial.X (0 : Fin r) := by
      rw [← zero_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
    rw [map_mul, hX, map_mul]
    rfl
  · change Ideal.Quotient.mk J₁ (TauCeti.dehomogenize 1 (MvPolynomial.X 1 * F.1)) = _
    simp [TauCeti.dehomogenize_X]

/-- On the overlap `ChartOverlapQuot J₀`, `loc₀ y₀ * φ⁻¹(loc₁ y₁) = 1`. -/
lemma chartLocHom_X_zero_mul_symm_eq_one
    {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))) :
    chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0)) *
      (chartOverlapEquiv hglue).symm
        (chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0))) = 1 := by
  rw [chartLocHom_mk, chartLocHom_mk, chartOverlapEquiv_symm_mk,
    projChartOverlapEquiv_algebraMap, projChartOverlapBaseHom_X_zero,
    ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

/-- **Koszul surjectivity on twisted sections**: whenever `twoChartCechDiff hglue n` is
surjective, every section in `H⁰(n + 2)` is of the form `Z₀ · s₀ + Z₁ · s₁` with
`s₀, s₁ ∈ H⁰(n + 1)`. -/
theorem twoChartTwistedH0_koszul_surj
    {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    {n : ℕ} (hsurj : Function.Surjective (twoChartCechDiff hglue n))
    (s : TwoChartTwistedH0 hglue (n + 2)) :
    ∃ s₀ s₁ : TwoChartTwistedH0 hglue (n + 1),
      s = twoChartMulZ0 hglue (n + 1) s₀ + twoChartMulZ1 hglue (n + 1) s₁ := by
  let y₀ : ChartQuot J₀ := Ideal.Quotient.mk J₀ (MvPolynomial.X 0)
  let y₁ : ChartQuot J₁ := Ideal.Quotient.mk J₁ (MvPolynomial.X 0)
  let ly₀ : ChartOverlapQuot J₀ := chartLocHom J₀ y₀
  let u : ChartOverlapQuot J₀ := (chartOverlapEquiv hglue).symm (chartLocHom J₁ y₁)
  have hly₀u : ly₀ * u = 1 := chartLocHom_X_zero_mul_symm_eq_one hglue
  have hs_rel : chartLocHom J₀ s.1.1 =
      ly₀ ^ (n + 2) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp s.2)
  obtain ⟨⟨a₁, b₀'⟩, hsol⟩ :=
    hsurj (ly₀ ^ (n + 1) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2))
  rw [twoChartCechDiff_apply] at hsol
  let b₀ : ChartQuot J₁ := -b₀'
  let a₀ : ChartQuot J₀ := s.1.1 - y₀ * a₁
  let b₁ : ChartQuot J₁ := s.1.2 - y₁ * b₀
  have h0_mem : (a₀, b₀) ∈ LinearMap.ker (twoChartCechDiff hglue (n + 1)) := by
    rw [LinearMap.mem_ker, twoChartCechDiff_apply]
    change chartLocHom J₀ (s.1.1 - y₀ * a₁) -
      ly₀ ^ (n + 1) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ (-b₀')) = 0
    rw [map_sub, map_mul, map_neg, map_neg, mul_neg, sub_neg_eq_add, hs_rel]
    have hpow : ly₀ ^ (n + 2) = ly₀ * ly₀ ^ (n + 1) := by rw [pow_succ']
    have hpow1 : ly₀ ^ (n + 1) = ly₀ * ly₀ ^ n := by rw [pow_succ']
    calc ly₀ ^ (n + 2) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2) -
          ly₀ * chartLocHom J₀ a₁ +
          ly₀ ^ (n + 1) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ b₀')
        = ly₀ * (ly₀ ^ (n + 1) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2) -
            (chartLocHom J₀ a₁ -
              ly₀ ^ n * (chartOverlapEquiv hglue).symm (chartLocHom J₁ b₀'))) := by
          rw [hpow, hpow1]; ring
      _ = 0 := by rw [hsol, sub_self, mul_zero]
  have h1_mem : (a₁, b₁) ∈ LinearMap.ker (twoChartCechDiff hglue (n + 1)) := by
    rw [LinearMap.mem_ker, twoChartCechDiff_apply]
    change chartLocHom J₀ a₁ -
      ly₀ ^ (n + 1) *
        (chartOverlapEquiv hglue).symm (chartLocHom J₁ (s.1.2 - y₁ * -b₀')) = 0
    rw [map_sub, map_mul, map_neg, map_sub, map_mul, map_neg]
    have hpow_u : ly₀ ^ (n + 1) * u = ly₀ ^ n := by
      rw [pow_succ, mul_assoc, hly₀u, mul_one]
    calc chartLocHom J₀ a₁ -
          ly₀ ^ (n + 1) * ((chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2) -
            u * -(chartOverlapEquiv hglue).symm (chartLocHom J₁ b₀'))
        = (chartLocHom J₀ a₁ -
            (ly₀ ^ (n + 1) * u) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ b₀')) -
          ly₀ ^ (n + 1) * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2) := by ring
      _ = 0 := by rw [hpow_u, hsol, sub_self]
  refine ⟨⟨(a₀, b₀), h0_mem⟩, ⟨(a₁, b₁), h1_mem⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change s.1.1 = a₀ + y₀ * a₁; dsimp only [a₀]; ring
  · change s.1.2 = y₁ * b₀ + b₁; dsimp only [b₁]; ring

/-- Multiplication by `Z₀^a * Z₁^b` on `TwoChartTwistedH0 hglue m`, landing in
`H⁰(m + a + b)`. -/
def twoChartMulZ0PowZ1Pow
    {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m a b : ℕ) :
    TwoChartTwistedH0 hglue m →ₗ[A] TwoChartTwistedH0 hglue (m + a + b) where
  toFun s :=
    ⟨(Ideal.Quotient.mk J₀ (MvPolynomial.X 0) ^ b * s.1.1,
      Ideal.Quotient.mk J₁ (MvPolynomial.X 0) ^ a * s.1.2), by
      rw [LinearMap.mem_ker, twoChartCechDiff_apply, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow]
      let ly₀ := chartLocHom J₀ (Ideal.Quotient.mk J₀ (MvPolynomial.X 0))
      let u := (chartOverlapEquiv hglue).symm
        (chartLocHom J₁ (Ideal.Quotient.mk J₁ (MvPolynomial.X 0)))
      have hly₀u : ly₀ * u = 1 := chartLocHom_X_zero_mul_symm_eq_one hglue
      have hs := sub_eq_zero.mp (LinearMap.mem_ker.mp s.2)
      rw [hs]
      change ly₀ ^ b * (ly₀ ^ m * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2)) -
        ly₀ ^ (m + a + b) * (u ^ a * (chartOverlapEquiv hglue).symm (chartLocHom J₁ s.1.2)) = 0
      have hpow : ly₀ ^ (m + a + b) * u ^ a = ly₀ ^ b * ly₀ ^ m := by
        rw [pow_add, pow_add, mul_assoc (ly₀ ^ m), mul_comm (ly₀ ^ a) (ly₀ ^ b),
          ← mul_assoc (ly₀ ^ m), mul_assoc _ (ly₀ ^ a), ← mul_pow, hly₀u, one_pow,
          mul_one, mul_comm]
      rw [← mul_assoc (ly₀ ^ b), ← mul_assoc (ly₀ ^ (m + a + b)), hpow, sub_self]⟩
  map_add' s t := by apply Subtype.ext; ext <;> simp [mul_add]
  map_smul' c s := by apply Subtype.ext; ext <;> simp

@[simp]
lemma twoChartMulZ0PowZ1Pow_val
    {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    (m a b : ℕ) (s : TwoChartTwistedH0 hglue m) :
    (twoChartMulZ0PowZ1Pow hglue m a b s).1 =
      (Ideal.Quotient.mk J₀ (MvPolynomial.X 0) ^ b * s.1.1,
       Ideal.Quotient.mk J₁ (MvPolynomial.X 0) ^ a * s.1.2) := rfl

/-- Compatibility of `twoChartEval` with multiplying by `Z₀^a * Z₁^b`. -/
lemma twoChartEval_mul_X0_pow_X1_pow
    {J₀ J₁ : Ideal (MvPolynomial (Fin r) A)}
    (hglue :
      (J₀.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A)))).map
        (projChartOverlapEquiv A r).toRingHom =
      J₁.map (algebraMap (MvPolynomial (Fin r) A)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) A))))
    {m a b : ℕ} (F : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A m) :
    twoChartEval hglue (m + a + b)
        ⟨MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * F.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have h1 := (((MvPolynomial.isHomogeneous_X A (0 : Fin (r + 1))).pow a).mul
            ((MvPolynomial.isHomogeneous_X A (1 : Fin (r + 1))).pow b)).mul
            ((MvPolynomial.mem_homogeneousSubmodule m F.1).mp F.2)
          rwa [show 1 * a + 1 * b + m = m + a + b by omega] at h1⟩ =
      twoChartMulZ0PowZ1Pow hglue m a b (twoChartEval hglue m F) := by
  apply Subtype.ext
  apply Prod.ext
  · change Ideal.Quotient.mk J₀
      (TauCeti.dehomogenize 0 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * F.1)) = _
    have hX1 : TauCeti.dehomogenize (R := A) (0 : Fin (r + 1)) (MvPolynomial.X (1 : Fin (r + 1))) =
        MvPolynomial.X (0 : Fin r) := by
      rw [← zero_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
    simp only [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
      one_pow, one_mul, hX1]
    rfl
  · change Ideal.Quotient.mk J₁
      (TauCeti.dehomogenize 1 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * F.1)) = _
    have hX0 : TauCeti.dehomogenize (R := A) (1 : Fin (r + 1)) (MvPolynomial.X (0 : Fin (r + 1))) =
        MvPolynomial.X (0 : Fin r) := by
      rw [← one_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
    simp only [map_mul, map_pow, hX0, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
      one_pow, mul_one]
    rfl

/-- Membership in the extension of an ideal `I` to `Localization.Away s` is equivalent to
being annihilated into `I` by a power of `s`. -/
lemma mem_map_locAway_iff {P : Type u} [CommRing P] (I : Ideal P) (s p : P) :
    algebraMap P (Localization.Away s) p ∈ I.map (algebraMap P (Localization.Away s)) ↔
      ∃ e : ℕ, s ^ e * p ∈ I := by
  constructor
  · intro hp
    obtain ⟨⟨c, hc⟩, d, hcd⟩ := locNormalSection_rep I s ⟨algebraMap P _ p, hp⟩
    have hmul : algebraMap P (Localization.Away s) (s ^ d * p) =
        algebraMap P (Localization.Away s) c := by
      have h1 := congrArg (algebraMap P (Localization.Away s) s ^ d * ·) hcd
      dsimp only at h1
      rw [map_mul, map_pow, h1, mul_comm (algebraMap P _ c), ← mul_assoc, ← mul_pow,
        IsLocalization.Away.mul_invSelf s, one_pow, one_mul]
    obtain ⟨⟨_, e, rfl⟩, he⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers s) (Localization.Away s)).mp hmul
    refine ⟨e + d, ?_⟩
    rw [pow_add, mul_assoc, he]
    exact I.mul_mem_left _ hc
  · rintro ⟨e, he⟩
    have hmem : algebraMap P (Localization.Away s) (s ^ e * p) ∈
        I.map (algebraMap P (Localization.Away s)) := Ideal.mem_map_of_mem _ he
    have hmul := (I.map (algebraMap P (Localization.Away s))).mul_mem_left
      (IsLocalization.Away.invSelf s ^ e) hmem
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf s),
      IsLocalization.Away.mul_invSelf s, one_pow, one_mul] at hmul
    exact hmul

end ConcreteTwoChart

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
