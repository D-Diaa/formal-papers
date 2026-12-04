module

public import PaperLib.Algebra.Homology.MonodromyCone.TotalComplex
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Connecting-Triangle Theorem for Monodromy Mapping Cones

Connecting-triangle theorem relating the equivariant snake connecting map on a cohomological short
exact sequence to the monodromy mapping-cone cohomology identifications, together with a concrete
`[Nontrivial]` Jordan-block witness over `ℚ`:

- **Cohomological connecting sequence**: `CochainComplex.connectingDeltaQuot`,
  `CochainComplex.connectingCokerEndo`, and `CochainComplex.connectingQuotModRes`.
- **Connecting-triangle theorem**: exact commutativity
  `CochainComplex.snakeConnecting_monodromyTotToKer` and derived-category TR2 anticommutativity
  `CochainComplex.derivedConnecting_monodromyTotToKer` for a degreewise short exact sequence
  `0 → K → A → B → 0` with commuting endomorphisms `(DK, DA, DB)` and `IsZero (B.homology k)`.
- **Concrete `[Nontrivial]` `ℚ`-witness**: `CochainComplex.monodromyCone_rat_witness` exhibiting
  a nontrivial Jordan-block monodromy endomorphism and an explicit class `α ∈ H¹(Tot_D(A))`
  evaluating to nonzero elements on both sides of the connecting-triangle theorem.

## Main declarations

* `CochainComplex.connectingDeltaQuot`, `CochainComplex.connectingCokerEndo`,
  `CochainComplex.homologyMap_DA_comp_f`, `CochainComplex.connectingQuotModRes`,
  `CochainComplex.snakeConnecting_monodromyTotToKer`,
  `CochainComplex.derivedConnecting_monodromyTotToKer`, `CochainComplex.monodromyCone_rat_witness`.
-/

@[expose] public section

open CategoryTheory Limits

namespace CochainComplex

universe u v

section ConnectingTriangle

variable {R : Type v} [Ring R]
variable {S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)}

/-- Connecting map `(hS.δ (k - 1) k _).hom` descended modulo `im(res : H^{k-1}(A) → H^{k-1}(B))`. -/
noncomputable def connectingDeltaQuot (hS : S.ShortExact) (k : ℤ) :
    (S.X₃.homology (k - 1) ⧸
        LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom) →ₗ[R]
      S.X₁.homology k :=
  (LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom).liftQ
    (hS.δ (k - 1) k (sub_add_cancel k 1)).hom
    (le_of_eq (hS.homology_exact₃ (k - 1) k (sub_add_cancel k 1)).moduleCat_range_eq_ker)

@[simp]
theorem connectingDeltaQuot_mk (hS : S.ShortExact) (k : ℤ) (x : S.X₃.homology (k - 1)) :
    connectingDeltaQuot hS k (Submodule.Quotient.mk x) =
      (hS.δ (k - 1) k (sub_add_cancel k 1)).hom x := rfl

theorem connectingDeltaQuot_injective (hS : S.ShortExact) (k : ℤ) :
    Function.Injective (connectingDeltaQuot hS k) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  have hx : x ∈ LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom := by
    rw [(hS.homology_exact₃ (k - 1) k (sub_add_cancel k 1)).moduleCat_range_eq_ker]
    exact LinearMap.mem_ker.mpr hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem range_connectingDeltaQuot (hS : S.ShortExact) (k : ℤ) :
    LinearMap.range (connectingDeltaQuot hS k) =
      LinearMap.ker (HomologicalComplex.homologyMap S.f k).hom := by
  rw [← (hS.homology_exact₁ (k - 1) k (sub_add_cancel k 1)).moduleCat_range_eq_ker]
  ext y
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with | H x => exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem exact_connectingDeltaQuot_homologyMap (hS : S.ShortExact) (k : ℤ) :
    Function.Exact (connectingDeltaQuot hS k) (HomologicalComplex.homologyMap S.f k).hom :=
  LinearMap.exact_iff.mpr (range_connectingDeltaQuot hS k).symm

theorem homologyMap_f_surjective_of_isZero (hS : S.ShortExact) (k : ℤ)
    (hBk : IsZero (S.X₃.homology k)) :
    Function.Surjective (HomologicalComplex.homologyMap S.f k).hom := fun y ↦ by
  have _ : Subsingleton (S.X₃.homology k) := ModuleCat.isZero_iff_subsingleton.mp hBk
  have hy : y ∈ LinearMap.ker (HomologicalComplex.homologyMap S.g k).hom :=
    LinearMap.mem_ker.mpr (Subsingleton.elim _ 0)
  rw [← (hS.homology_exact₂ k).moduleCat_range_eq_ker] at hy
  exact hy

/-- Induced monodromy endomorphism on `H^{k-1}(S.X₃) ⧸ range (res)`. -/
noncomputable def connectingCokerEndo (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ) :
    Module.End R (S.X₃.homology (k - 1) ⧸
      LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom) :=
  (LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom).mapQ
    (LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom)
    (HomologicalComplex.homologyMap DB (k - 1)).hom fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]
      refine ⟨(HomologicalComplex.homologyMap DA (k - 1)).hom x, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
        ← HomologicalComplex.homologyMap_comp, hDB]

@[simp]
theorem connectingCokerEndo_mk (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ) (x : S.X₃.homology (k - 1)) :
    connectingCokerEndo (S := S) DA DB hDB k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((HomologicalComplex.homologyMap DB (k - 1)).hom x) := rfl

theorem homologyMap_DK_comp_connectingDeltaQuot (hS : S.ShortExact)
    (DK : S.X₁ ⟶ S.X₁) (DA : S.X₂ ⟶ S.X₂)
    (DB : S.X₃ ⟶ S.X₃) (hDK : S.f ≫ DA = DK ≫ S.f) (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ) :
    (HomologicalComplex.homologyMap DK k).hom ∘ₗ connectingDeltaQuot hS k =
      connectingDeltaQuot hS k ∘ₗ connectingCokerEndo (S := S) DA DB hDB k := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x₃ => ?_
  obtain ⟨z₁, hz₁⟩ :=
    S.X₁.moduleCat_homologyπ_surjective k ((hS.δ (k - 1) k (sub_add_cancel k 1)).hom x₃)
  obtain ⟨x₂, z₃, hdx₂, hx₂, rfl⟩ :=
    hS.moduleCat_exists_d_eq_of_δ_eq (k - 1) k (sub_add_cancel k 1) x₃ z₁ hz₁.symm
  simp only [LinearMap.comp_apply, connectingDeltaQuot_mk, connectingCokerEndo_mk]
  rw [← hz₁, HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  symm
  refine hS.moduleCat_δ_homologyπ (k - 1) k (sub_add_cancel k 1)
    (HomologicalComplex.cyclesMap DB (k - 1) z₃) ((DA.f (k - 1)).hom x₂) ?_
    (HomologicalComplex.cyclesMap DK k z₁) ?_
  · rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, ← hx₂]
    change (S.g.f (k - 1)).hom ((DA.f (k - 1)).hom x₂) =
      (DB.f (k - 1)).hom ((S.g.f (k - 1)).hom x₂)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, hDB]
  · rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.Hom.comm_apply DA (k - 1) k x₂]
    change (S.f.f k).hom ((DK.f k).hom ((S.X₁.iCycles k).hom z₁)) =
      (DA.f k).hom ((S.X₂.d (k - 1) k).hom x₂)
    rw [hdx₂]
    exact (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (congrArg (fun φ : S.X₁ ⟶ S.X₂ ↦ φ.f k) hDK))
      ((S.X₁.iCycles k).hom z₁)).symm

private lemma up_next_int (k : ℤ) : (ComplexShape.up ℤ).next k = k + 1 :=
  (ComplexShape.up ℤ).next_eq' rfl

private lemma up_prev_int (k : ℤ) : (ComplexShape.up ℤ).prev k = k - 1 :=
  (ComplexShape.up ℤ).prev_eq' (sub_add_cancel k 1)

/-- Commutativity of induced homology maps `H^k(DA) ∘ H^k(S.f) = H^k(S.f) ∘ H^k(DK)` from
`S.f ≫ DA = DK ≫ S.f`. -/
theorem homologyMap_DA_comp_f (DK : S.X₁ ⟶ S.X₁) (DA : S.X₂ ⟶ S.X₂)
    (hDK : S.f ≫ DA = DK ≫ S.f) (k : ℤ) :
    (HomologicalComplex.homologyMap DA k).hom ∘ₗ (HomologicalComplex.homologyMap S.f k).hom =
      (HomologicalComplex.homologyMap S.f k).hom ∘ₗ (HomologicalComplex.homologyMap DK k).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, hDK]

/-- Natural quotient projection `H^{k-1}(S.X₃) ⧸ range H^{k-1}(DB) →ₗ[R]
(H^{k-1}(S.X₃) ⧸ range res) ⧸ range connectingCokerEndo`. -/
noncomputable def connectingQuotModRes (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ) :
    (S.X₃.homology (k - 1) ⧸ LinearMap.range (HomologicalComplex.homologyMap DB (k - 1)).hom) →ₗ[R]
      ((S.X₃.homology (k - 1) ⧸
          LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom) ⧸
        LinearMap.range (connectingCokerEndo (S := S) DA DB hDB k)) :=
  (LinearMap.range (HomologicalComplex.homologyMap DB (k - 1)).hom).liftQ
    ((LinearMap.range (connectingCokerEndo (S := S) DA DB hDB k)).mkQ ∘ₗ
      (LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom).mkQ)
    (LinearMap.range_le_ker_iff.mpr <| by
      ext x
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨Submodule.Quotient.mk x, rfl⟩)

@[simp]
theorem connectingQuotModRes_mk (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ) (x : S.X₃.homology (k - 1)) :
    connectingQuotModRes (S := S) DA DB hDB k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x) := rfl

theorem connectingQuotModRes_surjective (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ) :
    Function.Surjective (connectingQuotModRes (S := S) DA DB hDB k) := fun q ↦ by
  induction q using Submodule.Quotient.induction_on with | H q => ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem connectingQuotModRes_injective_of_range_eq_bot (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDB : S.g ≫ DB = DA ≫ S.g) (k : ℤ)
    (hres : LinearMap.range (HomologicalComplex.homologyMap S.g (k - 1)).hom = ⊥) :
    Function.Injective (connectingQuotModRes (S := S) DA DB hDB k) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  rw [connectingQuotModRes_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨y, hy⟩ := hq
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  rw [connectingCokerEndo_mk, Submodule.Quotient.eq, hres, Submodule.mem_bot, sub_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, hy⟩

/-- **Connecting-triangle theorem**: for a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`
with commuting endomorphisms `(DK, DA, DB)` and `IsZero (S.X₃.homology k)`,
`snakeConnecting (monodromyTotToKer α)` equals
`connectingQuotModRes (monodromyTotHomologyEquivCoker (res_* α))`. -/
theorem snakeConnecting_monodromyTotToKer (hS : S.ShortExact)
    (DK : S.X₁ ⟶ S.X₁) (DA : S.X₂ ⟶ S.X₂)
    (DB : S.X₃ ⟶ S.X₃) (hDK : S.f ≫ DA = DK ≫ S.f) (hDB : S.g ≫ DB = DA ≫ S.g)
    (k : ℤ) (hBk : IsZero (S.X₃.homology k)) (α : (monodromyTot S.X₂ DA).homology k) :
    LinearMap.snakeConnecting
        (connectingDeltaQuot hS k) (HomologicalComplex.homologyMap S.f k).hom
        (connectingDeltaQuot_injective hS k) (range_connectingDeltaQuot hS k)
        (homologyMap_f_surjective_of_isZero hS k hBk)
        (connectingCokerEndo (S := S) DA DB hDB k)
        (HomologicalComplex.homologyMap DK k).hom (HomologicalComplex.homologyMap DA k).hom
        (homologyMap_DK_comp_connectingDeltaQuot hS DK DA DB hDK hDB k)
        (homologyMap_DA_comp_f (S := S) DK DA hDK k)
        (monodromyTotToKer S.X₂ DA k α) =
      connectingQuotModRes (S := S) DA DB hDB k
        (monodromyTotHomologyEquivCoker S.X₃ DB k hBk
          ((HomologicalComplex.homologyMap (monodromyTotMap S.g hDB) k).hom α)) := by
  have hk := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS k
  have hk_prev := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS (k - 1)
  have _ : Subsingleton (S.X₃.homology k) := ModuleCat.isZero_iff_subsingleton.mp hBk
  obtain ⟨z_tot, rfl⟩ := (monodromyTot S.X₂ DA).moduleCat_homologyπ_surjective k α
  let zw : (monodromyTot S.X₂ DA).X k := ((monodromyTot S.X₂ DA).iCycles k).hom z_tot
  have hdzw : ((monodromyTot S.X₂ DA).d k (k + 1)).hom
      (monodromyTotMk (monodromyTotFstProj zw) (monodromyTotSndProj zw)) = 0 :=
    (monodromyTot S.X₂ DA).moduleCat_d_iCycles_apply k (k + 1) z_tot
  obtain ⟨hdz, hdw⟩ := (monodromyTot_d_apply_eq_zero_iff S.X₂ DA k
    (monodromyTotFstProj zw) (monodromyTotSndProj zw)).mp hdzw
  have hz_tot_eq : z_tot =
      (monodromyTot S.X₂ DA).moduleCatCyclesMk
        (monodromyTotMk (monodromyTotFstProj zw) (monodromyTotSndProj zw))
        (k + 1) (up_next_int k) hdzw :=
    (monodromyTot S.X₂ DA).moduleCat_iCycles_injective k (by
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl)
  have hgz_d : (S.X₃.d k (k + 1)).hom ((S.g.f k).hom (monodromyTotFstProj zw)) = 0 := by
    rw [HomologicalComplex.Hom.comm_apply, hdz, map_zero]
  have hgz_0 : (S.X₃.homologyπ k).hom
      (S.X₃.moduleCatCyclesMk ((S.g.f k).hom (monodromyTotFstProj zw)) (k + 1)
        (up_next_int k) hgz_d) = 0 :=
    Subsingleton.elim _ 0
  obtain ⟨b₃, hb₃⟩ := (S.X₃.moduleCat_homologyπ_eq_zero_iff (m := k - 1) (up_prev_int k) _).mp hgz_0
  have hb₃_coe : (S.X₃.d (k - 1) k).hom b₃ = (S.g.f k).hom (monodromyTotFstProj zw) := by
    have h := congrArg (fun u ↦ (S.X₃.iCycles k).hom u) hb₃
    simpa [HomologicalComplex.moduleCat_iCycles_toCycles_apply] using h
  obtain ⟨b₂, hb₂'⟩ := hk_prev.surjective_g b₃
  have hb₂ : (S.g.f (k - 1)).hom b₂ = b₃ := hb₂'
  have hex_k : (S.g.f k).hom (monodromyTotFstProj zw - (S.X₂.d (k - 1) k).hom b₂) = 0 := by
    rw [map_sub, ← HomologicalComplex.Hom.comm_apply, hb₂, hb₃_coe, sub_self]
  obtain ⟨z₁, hz₁'⟩ := (ShortComplex.moduleCat_exact_iff _).mp hk.exact _ hex_k
  have hz₁ : (S.f.f k).hom z₁ = monodromyTotFstProj zw - (S.X₂.d (k - 1) k).hom b₂ := hz₁'
  have hk_next := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS (k + 1)
  have hdz₁ : (S.X₁.d k (k + 1)).hom z₁ = 0 := hk_next.injective_f <| by
    change (S.f.f (k + 1)).hom ((S.X₁.d k (k + 1)).hom z₁) = (S.f.f (k + 1)).hom 0
    rw [← HomologicalComplex.Hom.comm_apply, hz₁, map_sub, hdz,
      S.X₂.d_comp_d_apply (k - 1) k (k + 1), sub_self, map_zero]
  let zc₁ := S.X₁.moduleCatCyclesMk z₁ (k + 1) (up_next_int k) hdz₁
  let x₂ : S.X₂.X (k - 1) := monodromyTotSndProj zw - (DA.f (k - 1)).hom b₂
  have hdx₂_eq : (S.X₂.d (k - 1) k).hom x₂ = (S.f.f k).hom ((DK.f k).hom z₁) := by
    dsimp only [x₂]
    rw [map_sub, ← hdw]
    have hD_comm : (DA.f k).hom ((S.X₂.d (k - 1) k).hom b₂) =
        (S.X₂.d (k - 1) k).hom ((DA.f (k - 1)).hom b₂) :=
      (HomologicalComplex.Hom.comm_apply DA (k - 1) k b₂).symm
    rw [← hD_comm, ← map_sub, ← hz₁]
    change (DA.f k).hom ((S.f.f k).hom z₁) = (S.f.f k).hom ((DK.f k).hom z₁)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, hDK]
  have hdx₃_c : (S.X₃.d (k - 1) k).hom ((S.g.f (k - 1)).hom x₂) = 0 := by
    rw [HomologicalComplex.Hom.comm_apply, hdx₂_eq]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, S.zero]
    rfl
  let zc₃ := S.X₃.moduleCatCyclesMk ((S.g.f (k - 1)).hom x₂) k (by rw [up_next_int]; omega) hdx₃_c
  have hf_lift : (HomologicalComplex.homologyMap S.f k).hom ((S.X₁.homologyπ k).hom zc₁) =
      (monodromyTotToKer S.X₂ DA k (((monodromyTot S.X₂ DA).homologyπ k).hom z_tot)).1 := by
    rw [hz_tot_eq, monodromyTotToKer_homologyπ_mk S.X₂ DA k (monodromyTotFstProj zw)
      (monodromyTotSndProj zw) hdzw hdz, HomologicalComplex.moduleCat_homologyMap_homologyπ]
    refine (S.X₂.moduleCat_homologyπ_eq_iff (m := k - 1) (up_prev_int k) _ _).mpr ⟨-b₂, ?_⟩
    simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, zc₁]
    change (S.X₂.d (k - 1) k).hom (-b₂) = (S.f.f k).hom z₁ - monodromyTotFstProj zw
    rw [hz₁, map_neg, sub_sub_cancel_left]
  have hδ_eq : connectingDeltaQuot hS k (Submodule.Quotient.mk ((S.X₃.homologyπ (k - 1)).hom zc₃)) =
      (HomologicalComplex.homologyMap DK k).hom ((S.X₁.homologyπ k).hom zc₁) := by
    rw [connectingDeltaQuot_mk, HomologicalComplex.moduleCat_homologyMap_homologyπ]
    refine hS.moduleCat_δ_homologyπ (k - 1) k (sub_add_cancel k 1) zc₃ x₂ (by simp [zc₃])
      (HomologicalComplex.cyclesMap DK k zc₁) ?_
    simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, zc₁]
    exact hdx₂_eq.symm
  rw [LinearMap.snakeConnecting_apply_of_eq _ _ _ _ _ _ _ _ _ _ _ hf_lift hδ_eq]
  rw [hz_tot_eq]
  change Submodule.Quotient.mk (Submodule.Quotient.mk ((S.X₃.homologyπ (k - 1)).hom zc₃)) =
    connectingQuotModRes (S := S) DA DB hDB k
      (monodromyTotHomologyEquivCoker S.X₃ DB k hBk
        ((HomologicalComplex.homologyMap (monodromyTotMap S.g hDB) k).hom
          (((monodromyTot S.X₂ DA).homologyπ k).hom
            ((monodromyTot S.X₂ DA).moduleCatCyclesMk
              (monodromyTotMk (monodromyTotFstProj zw) (monodromyTotSndProj zw))
              (k + 1) (up_next_int k) hdzw))))
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  have hres_d : ((monodromyTot S.X₃ DB).d k (k + 1)).hom
      (monodromyTotMk ((S.g.f k).hom (monodromyTotFstProj zw))
        ((S.g.f (k - 1)).hom (monodromyTotSndProj zw))) = 0 := by
    rw [← monodromyTotMap_f_apply S.g hDB, HomologicalComplex.Hom.comm_apply, hdzw, map_zero]
  change Submodule.Quotient.mk (Submodule.Quotient.mk ((S.X₃.homologyπ (k - 1)).hom zc₃)) =
    connectingQuotModRes (S := S) DA DB hDB k
      (monodromyTotHomologyEquivCoker S.X₃ DB k hBk
        (((monodromyTot S.X₃ DB).homologyπ k).hom
          ((monodromyTot S.X₃ DB).moduleCatCyclesMk
            (monodromyTotMk ((S.g.f k).hom (monodromyTotFstProj zw))
              ((S.g.f (k - 1)).hom (monodromyTotSndProj zw)))
            (k + 1) (up_next_int k) hres_d)))
  rw [monodromyTotHomologyEquivCoker_apply_mk S.X₃ DB k hBk _ _ hres_d hb₃_coe,
    connectingQuotModRes_mk]
  congr 3
  apply S.X₃.moduleCat_iCycles_injective
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, zc₃, x₂, map_sub]
  have hgD : (DB.f (k - 1)).hom b₃ = (S.g.f (k - 1)).hom ((DA.f (k - 1)).hom b₂) := by
    rw [← hb₂, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, hDB]
  rw [hgD]

/-- **Derived-category TR2 anticommutativity**: for `derivedConnecting := -snakeConnecting`,
`derivedConnecting (monodromyTotToKer α)` equals
`-(connectingQuotModRes (monodromyTotHomologyEquivCoker (res_* α)))`. -/
theorem derivedConnecting_monodromyTotToKer
    {S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)} (hS : S.ShortExact)
    (DK : S.X₁ ⟶ S.X₁) (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
    (hDK : S.f ≫ DA = DK ≫ S.f) (hDB : S.g ≫ DB = DA ≫ S.g)
    (k : ℤ) (hBk : IsZero (S.X₃.homology k)) (α : (monodromyTot S.X₂ DA).homology k) :
    LinearMap.derivedConnecting
        (connectingDeltaQuot hS k) (HomologicalComplex.homologyMap S.f k).hom
        (connectingDeltaQuot_injective hS k) (range_connectingDeltaQuot hS k)
        (homologyMap_f_surjective_of_isZero hS k hBk)
        (connectingCokerEndo (S := S) DA DB hDB k)
        (HomologicalComplex.homologyMap DK k).hom (HomologicalComplex.homologyMap DA k).hom
        (homologyMap_DK_comp_connectingDeltaQuot hS DK DA DB hDK hDB k)
        (homologyMap_DA_comp_f (S := S) DK DA hDK k)
        (monodromyTotToKer S.X₂ DA k α) =
      -(connectingQuotModRes (S := S) DA DB hDB k
        (monodromyTotHomologyEquivCoker S.X₃ DB k hBk
          ((HomologicalComplex.homologyMap (monodromyTotMap S.g hDB) k).hom α))) := by
  rw [LinearMap.derivedConnecting_apply,
    snakeConnecting_monodromyTotToKer hS DK DA DB hDK hDB k hBk α]

end ConnectingTriangle

section Witnesses

private def ratWitnessKObj : ℤ → ModuleCat.{0} ℚ
  | Int.ofNat 1 => ModuleCat.of ℚ (ℚ × ℚ)
  | _ => ModuleCat.of ℚ PUnit

private def ratWitnessAObj : ℤ → ModuleCat.{0} ℚ
  | Int.ofNat 0 => ModuleCat.of ℚ ℚ
  | Int.ofNat 1 => ModuleCat.of ℚ (ℚ × ℚ)
  | _ => ModuleCat.of ℚ PUnit

private def ratWitnessBObj : ℤ → ModuleCat.{0} ℚ
  | Int.ofNat 0 => ModuleCat.of ℚ ℚ
  | _ => ModuleCat.of ℚ PUnit

private noncomputable def monodromyConeWitnessK : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X := ratWitnessKObj
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.comp_zero

private noncomputable def monodromyConeWitnessA : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X := ratWitnessAObj
  d i j := match i, j with
    | Int.ofNat 0, Int.ofNat 1 => ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
    | _, _ => 0
  shape i j hij := by
    match i, j with
    | Int.ofNat 0, Int.ofNat 1 => exact False.elim (hij rfl)
    | Int.ofNat 0, Int.ofNat 0 => rfl
    | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
    | Int.ofNat 0, Int.negSucc _ => rfl
    | Int.ofNat (_ + 1), _ => rfl
    | Int.negSucc _, _ => rfl
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.up_Rel] at hij hjk
    rcases i with (_ | _) | _
    · change (0 : ℤ) + 1 = j at hij
      have hj : j = 1 := by omega
      have hk : k = 2 := by omega
      subst hj; subst hk
      exact Limits.comp_zero
    · exact Limits.zero_comp
    · exact Limits.zero_comp

private noncomputable def monodromyConeWitnessB : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X := ratWitnessBObj
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.comp_zero

private noncomputable def ratWitnessF : monodromyConeWitnessK ⟶ monodromyConeWitnessA where
  f k := match k with
    | Int.ofNat 1 => 𝟙 (ModuleCat.of ℚ (ℚ × ℚ))
    | _ => 0
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := by omega
      subst hj
      exact Limits.zero_comp.trans Limits.zero_comp.symm
    · have hA0 : monodromyConeWitnessA.d i j = 0 := by
        rcases i with (_ | _) | _
        · exact False.elim (hi rfl)
        · rfl
        · rfl
      rw [hA0]
      exact Limits.comp_zero.trans Limits.zero_comp.symm

private noncomputable def ratWitnessG : monodromyConeWitnessA ⟶ monodromyConeWitnessB where
  f k := match k with
    | Int.ofNat 0 => 𝟙 (ModuleCat.of ℚ ℚ)
    | _ => 0
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := by omega
      subst hj
      exact Limits.comp_zero.trans Limits.comp_zero.symm
    · have hA0 : monodromyConeWitnessA.d i j = 0 := by
        rcases i with (_ | _) | _
        · exact False.elim (hi rfl)
        · rfl
        · rfl
      rw [hA0]
      exact Limits.comp_zero.trans Limits.zero_comp.symm

/-- Concrete `[Nontrivial]` witness over `ℚ`: degreewise short exact sequence `0 → K → A → B → 0`
with nontrivial Jordan-block monodromy `D (x, y) = (y, 0)` in degree `1`, `IsZero (B.homology 1)`,
and an explicit cocycle `α ∈ H¹(Tot_D(A))` evaluating to nonzero elements on both sides of the
connecting-triangle theorem. -/
theorem monodromyCone_rat_witness :
    ∃ (S : ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℤ)) (hS : S.ShortExact)
      (DK : S.X₁ ⟶ S.X₁) (DA : S.X₂ ⟶ S.X₂) (DB : S.X₃ ⟶ S.X₃)
      (hDK : S.f ≫ DA = DK ≫ S.f) (hDB : S.g ≫ DB = DA ≫ S.g)
      (hB1 : IsZero (S.X₃.homology 1)) (α : (monodromyTot S.X₂ DA).homology 1),
      DA ≠ 0 ∧
        monodromyTotToKer S.X₂ DA 1 α ≠ 0 ∧
        connectingQuotModRes (S := S) DA DB hDB 1
          (monodromyTotHomologyEquivCoker S.X₃ DB 1 hB1
            ((HomologicalComplex.homologyMap (monodromyTotMap S.g hDB) 1).hom α)) ≠ 0 ∧
        LinearMap.snakeConnecting
          (connectingDeltaQuot hS 1) (HomologicalComplex.homologyMap S.f 1).hom
          (connectingDeltaQuot_injective hS 1) (range_connectingDeltaQuot hS 1)
          (homologyMap_f_surjective_of_isZero hS 1 hB1)
          (connectingCokerEndo (S := S) DA DB hDB 1)
          (HomologicalComplex.homologyMap DK 1).hom (HomologicalComplex.homologyMap DA 1).hom
          (homologyMap_DK_comp_connectingDeltaQuot hS DK DA DB hDK hDB 1)
          (homologyMap_DA_comp_f (S := S) DK DA hDK 1)
          (monodromyTotToKer S.X₂ DA 1 α) ≠ 0 := by
  let S : ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
    ShortComplex.mk ratWitnessF ratWitnessG (HomologicalComplex.hom_ext _ _ fun k ↦ by
      rcases k with (_ | _ | _) | _
      · exact Limits.zero_comp
      · exact Limits.comp_zero
      · exact Limits.zero_comp
      · exact Limits.zero_comp)
  have hS : S.ShortExact := by
    rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
    intro k
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · rcases k with (_ | _ | _) | _
      · intro x
        constructor
        · intro hx; exact ⟨PUnit.unit, hx.symm⟩
        · rintro ⟨_, rfl⟩; rfl
      · intro x
        constructor
        · intro _; exact ⟨x, rfl⟩
        · intro _; rfl
      · intro x
        constructor
        · intro _; exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit.{1}) _ x⟩
        · intro _; rfl
      · intro x
        constructor
        · intro _; exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit.{1}) _ x⟩
        · intro _; rfl
    · rcases k with (_ | _ | _) | _
      · intro a b _; exact Subsingleton.elim (α := PUnit.{1}) a b
      · intro _ _ hab; exact hab
      · intro a b _; exact Subsingleton.elim (α := PUnit.{1}) a b
      · intro a b _; exact Subsingleton.elim (α := PUnit.{1}) a b
    · rcases k with (_ | _ | _) | _
      · intro y; exact ⟨y, rfl⟩
      · intro y; exact ⟨0, Subsingleton.elim (α := PUnit.{1}) _ y⟩
      · intro y; exact ⟨0, Subsingleton.elim (α := PUnit.{1}) _ y⟩
      · intro y; exact ⟨0, Subsingleton.elim (α := PUnit.{1}) _ y⟩
  let jordan : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun xy ↦ (xy.2, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let DK : monodromyConeWitnessK ⟶ monodromyConeWitnessK :=
    { f := fun k ↦ match k with
        | Int.ofNat 1 => ModuleCat.ofHom jordan
        | _ => 0
      comm' := fun _ _ _ ↦ Limits.comp_zero.trans Limits.zero_comp.symm }
  let DA : monodromyConeWitnessA ⟶ monodromyConeWitnessA :=
    { f := fun k ↦ match k with
        | Int.ofNat 1 => ModuleCat.ofHom jordan
        | _ => 0
      comm' := fun i j hij ↦ by
        rw [ComplexShape.up_Rel] at hij
        by_cases hi : i = 0
        · subst hi
          have hj : j = 1 := by omega
          subst hj
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
          change ((LinearMap.inl ℚ ℚ ℚ) 0 : ℚ × ℚ) = jordan (t, 0)
          simp [jordan]
        · have hA0 : monodromyConeWitnessA.d i j = 0 := by
            rcases i with (_ | _) | _
            · exact False.elim (hi rfl)
            · rfl
            · rfl
          rw [hA0]
          exact Limits.comp_zero.trans Limits.zero_comp.symm }
  let DB : monodromyConeWitnessB ⟶ monodromyConeWitnessB := 0
  have hDK : S.f ≫ DA = DK ≫ S.f := HomologicalComplex.hom_ext _ _ fun k ↦ by
    rcases k with (_ | _ | _) | _
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
  have hDB : S.g ≫ DB = DA ≫ S.g := HomologicalComplex.hom_ext _ _ fun k ↦ by
    rcases k with (_ | _ | _) | _
    · exact Limits.comp_zero.trans Limits.zero_comp.symm
    · exact Limits.comp_zero.trans Limits.comp_zero.symm
    · exact Limits.comp_zero.trans Limits.zero_comp.symm
    · exact Limits.comp_zero.trans Limits.zero_comp.symm
  have hB1 : IsZero (S.X₃.homology 1) := by
    have _ : Subsingleton (S.X₃.X 1) := inferInstanceAs (Subsingleton PUnit.{1})
    have _ : Subsingleton (S.X₃.cycles 1) := Function.Injective.subsingleton
      (S.X₃.moduleCat_iCycles_injective 1)
    exact ModuleCat.isZero_iff_subsingleton.mpr <|
      Function.Surjective.subsingleton (S.X₃.moduleCat_homologyπ_surjective 1)
  have hdz : (S.X₂.d 1 (1 + 1)).hom ((0, 1) : ℚ × ℚ) = 0 := rfl
  let x1 : S.X₂.X 1 := ((0, 1) : ℚ × ℚ)
  let y0 : S.X₂.X (1 - 1) := (1 : ℚ)
  have hdzw : ((monodromyTot S.X₂ DA).d 1 (1 + 1)).hom (monodromyTotMk x1 y0) = 0 :=
    (monodromyTot_d_apply_eq_zero_iff S.X₂ DA 1 x1 y0).mpr ⟨rfl, rfl⟩
  let α : (monodromyTot S.X₂ DA).homology 1 :=
    ((monodromyTot S.X₂ DA).homologyπ 1).hom
      ((monodromyTot S.X₂ DA).moduleCatCyclesMk (monodromyTotMk x1 y0) (1 + 1) (up_next_int 1) hdzw)
  have hDA_ne : DA ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun φ : monodromyConeWitnessA ⟶ monodromyConeWitnessA ↦
      ((φ.f 1).hom (0, 1) : ℚ × ℚ).1) h
    change (1 : ℚ) = 0 at h1
    exact one_ne_zero h1
  have h_ker_ne : monodromyTotToKer S.X₂ DA 1 α ≠ 0 := fun h ↦ by
    have hval : (monodromyTotToKer S.X₂ DA 1 α).1 = 0 := congrArg Subtype.val h
    dsimp only [α] at hval
    rw [monodromyTotToKer_homologyπ_mk S.X₂ DA 1 x1 y0 hdzw hdz] at hval
    obtain ⟨b, hb⟩ := (S.X₂.moduleCat_homologyπ_eq_zero_iff (m := 1 - 1) (up_prev_int 1) _).mp hval
    have hb_coe := congrArg (fun u ↦ (S.X₂.iCycles 1).hom u) hb
    simp only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] at hb_coe
    change ((b, 0) : ℚ × ℚ) = (0, 1) at hb_coe
    exact zero_ne_one (congrArg Prod.snd hb_coe)
  have h_res_ne : connectingQuotModRes (S := S) DA DB hDB 1
      (monodromyTotHomologyEquivCoker S.X₃ DB 1 hB1
        ((HomologicalComplex.homologyMap (monodromyTotMap S.g hDB) 1).hom α)) ≠ 0 := by
    let px1 : S.X₃.X 1 := PUnit.unit
    let py0 : S.X₃.X (1 - 1) := (1 : ℚ)
    have hres_d : ((monodromyTot S.X₃ DB).d 1 (1 + 1)).hom (monodromyTotMk px1 py0) = 0 :=
      (monodromyTot_d_apply_eq_zero_iff S.X₃ DB 1 px1 py0).mpr ⟨rfl, rfl⟩
    have h_eq : (HomologicalComplex.homologyMap (monodromyTotMap S.g hDB) 1).hom α =
        ((monodromyTot S.X₃ DB).homologyπ 1).hom
          ((monodromyTot S.X₃ DB).moduleCatCyclesMk (monodromyTotMk px1 py0) (1 + 1)
            (up_next_int 1) hres_d) := by
      dsimp only [α]
      rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
      rfl
    have hdb0 : (S.X₃.d (1 - 1) 1).hom (0 : S.X₃.X (1 - 1)) = px1 := rfl
    rw [h_eq, monodromyTotHomologyEquivCoker_apply_mk S.X₃ DB 1 hB1 px1 py0 hres_d hdb0,
      connectingQuotModRes_mk]
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨q, hq⟩ := h0
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    rw [connectingCokerEndo_mk, Submodule.Quotient.eq] at hq
    simp only [DB, HomologicalComplex.homologyMap_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
      LinearMap.mem_range] at hq
    obtain ⟨a₀, ha₀⟩ := hq
    obtain ⟨za, rfl⟩ := S.X₂.moduleCat_homologyπ_surjective (1 - 1) a₀
    have hda₀ : (S.X₂.d 0 1).hom ((S.X₂.iCycles 0).hom za) = 0 :=
      S.X₂.moduleCat_d_iCycles_apply 0 1 za
    have hza0 : (S.X₂.iCycles 0).hom za = (0 : S.X₂.X 0) := congrArg Prod.fst hda₀
    have hg0 : (S.g.f 0).hom ((S.X₂.iCycles 0).hom za) = 0 := by rw [hza0, map_zero]
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, zero_sub, ← map_neg] at ha₀
    obtain ⟨u, hu⟩ :=
      (S.X₃.moduleCat_homologyπ_eq_iff (m := 1 - 1 - 1) (up_prev_int (1 - 1)) _ _).mp ha₀
    simp only [map_neg, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] at hu
    let g0 : ℚ := (S.g.f 0).hom ((S.X₂.iCycles 0).hom za)
    have hg0' : g0 = 0 := hg0
    have h0 : (0 : ℚ) = g0 - -((1 : ℚ) - 0) := hu
    rw [hg0', sub_zero, zero_sub, neg_neg] at h0
    exact zero_ne_one h0
  refine ⟨S, hS, DK, DA, DB, hDK, hDB, hB1, α, hDA_ne, h_ker_ne, h_res_ne, ?_⟩
  rw [snakeConnecting_monodromyTotToKer hS DK DA DB hDK hDB 1 hB1 α]
  exact h_res_ne

end Witnesses

end CochainComplex
