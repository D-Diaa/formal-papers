module

public import TauCeti.Algebra.Homology.Ext.AcyclicResolution

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Split-Injective Complex Collapsing for `Ext`

Let `K : CochainComplex C ℕ` be a complex of injective objects in an abelian category `C` which
is exact in every degree `q ≠ r`. Then:

1. `injective_opcycles_of_exactAt_ne`: `K.opcycles r` is injective (by induction up to `r`, every
   `K.cycles m` and `K.opcycles m` for `m < r` is injective and every short exact sequence
   splits).
2. `shiftTrunc K r`: the shifted truncation `K.opcycles r → K^{r+1} → K^{r+2} → ⋯` is an
   injective resolution of `K.homology r` with augmentation `shiftTruncι K r = K.homologyι r`.
3. `subsingleton_homology_map_of_lt`: for any additive functor `G : C ⥤ AddCommGrpCat`,
   `H^q(G(K)) = 0` for all `q < r`.
4. `homologyShiftTruncIso` / `homologyShiftTruncIso_naturality`:
   `H^{r + p}(G(K)) ≅ H^p(G(shiftTrunc K r))` naturally in `G`.
5. `extAddEquivHomologyShift` / `extAddEquivHomologyShift_naturality`:
   for any additive functor `G` corepresented by `P`,
   `Ext^p(P, K.homology r) ≃+ H^{r + p}(G(K))` naturally in `(P, G)`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w t

namespace AlgebraicGeometry

section SplitInjectiveCollapsing

variable {C : Type u} [Category.{v} C] [Abelian C]

omit [Abelian C] in
private lemma injective_of_splitEpi {A B : C} [Injective A] (p : A ⟶ B) (s : B ⟶ A)
    (hsp : s ≫ p = 𝟙 B) : Injective B :=
  ⟨fun {X Y} f ι _ ↦ ⟨Injective.factorThru (f ≫ s) ι ≫ p, by
    rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, hsp, Category.comp_id]⟩⟩

private lemma mono_fromOpcycles_of_exactAt (K : CochainComplex C ℕ) (m : ℕ) (hEx : K.ExactAt m) :
    Mono (K.fromOpcycles m (m + 1)) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hEx
  refine Preadditive.mono_of_cancel_zero _ fun g hg ↦ ?_
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (K.homologyIsKernel m (m + 1) (by simp)) g hg
  rw [← hl, hEx.eq_of_tgt l 0, Limits.zero_comp]

private lemma epi_toCycles_of_exactAt (K : CochainComplex C ℕ) (m : ℕ) (hEx : K.ExactAt (m + 1)) :
    Epi (K.toCycles m (m + 1)) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hEx
  refine Preadditive.epi_of_cancel_zero _ fun g hg ↦ ?_
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (K.homologyIsCokernel m (m + 1) (by simp)) g hg
  rw [← hl, hEx.eq_of_src l 0, Limits.comp_zero]

private lemma isIso_opcyclesToCycles_of_exactAt (K : CochainComplex C ℕ) (m : ℕ)
    (hExm : K.ExactAt m) (hExm1 : K.ExactAt (m + 1)) :
    IsIso (K.opcyclesToCycles m (m + 1)) := by
  have _ : Mono (K.fromOpcycles m (m + 1)) := mono_fromOpcycles_of_exactAt K m hExm
  have _ : Epi (K.toCycles m (m + 1)) := epi_toCycles_of_exactAt K m hExm1
  have _ : Mono (K.opcyclesToCycles m (m + 1)) :=
    mono_of_mono_fac (K.opcyclesToCycles_iCycles m (m + 1))
  have _ : Epi (K.opcyclesToCycles m (m + 1)) :=
    epi_of_epi_fac (K.pOpcycles_opcyclesToCycles m (m + 1))
  exact isIso_of_mono_of_epi (K.opcyclesToCycles m (m + 1))

private lemma shortExact_cycles_opcycles (K : CochainComplex C ℕ) (m : ℕ)
    (hEx : K.ExactAt m) :
    (ShortComplex.mk (K.iCycles m) (K.pOpcycles m)
      (by
        change (K.sc m).iCycles ≫ (K.sc m).pOpcycles = 0
        exact (ShortComplex.exact_iff_iCycles_pOpcycles_zero (K.sc m)).mp hEx)).ShortExact := by
  have hex : (K.sc m).Exact := hEx
  have _ : Epi (K.sc m).toCycles := hex.epi_toCycles
  have _ : Mono (K.sc m).fromOpcycles := hex.mono_fromOpcycles
  let Smid := ShortComplex.mk (K.sc m).iCycles (K.sc m).g (K.sc m).iCycles_g
  have hmid : Smid.Exact := by
    let φ₁ : K.sc m ⟶ Smid :=
      { τ₁ := (K.sc m).toCycles
        τ₂ := 𝟙 (K.sc m).X₂
        τ₃ := 𝟙 (K.sc m).X₃
        comm₁₂ := by
          change (K.sc m).toCycles ≫ (K.sc m).iCycles = (K.sc m).f ≫ 𝟙 _
          rw [Category.comp_id, ShortComplex.toCycles_i]
        comm₂₃ := by
          change 𝟙 _ ≫ (K.sc m).g = (K.sc m).g ≫ 𝟙 _
          rw [Category.comp_id, Category.id_comp] }
    have _ : Epi φ₁.τ₁ := inferInstanceAs (Epi (K.sc m).toCycles)
    have _ : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 (K.sc m).X₂))
    have _ : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 (K.sc m).X₃))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).mp hex
  refine ShortComplex.ShortExact.mk ?_
  let φ₂ : ShortComplex.mk (K.iCycles m) (K.pOpcycles m)
      (by
        change (K.sc m).iCycles ≫ (K.sc m).pOpcycles = 0
        exact (ShortComplex.exact_iff_iCycles_pOpcycles_zero (K.sc m)).mp hEx) ⟶ Smid :=
    { τ₁ := 𝟙 (K.sc m).cycles
      τ₂ := 𝟙 (K.sc m).X₂
      τ₃ := (K.sc m).fromOpcycles
      comm₁₂ := by
        change 𝟙 _ ≫ (K.sc m).iCycles = (K.sc m).iCycles ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp]
      comm₂₃ := by
        change 𝟙 _ ≫ (K.sc m).g = (K.sc m).pOpcycles ≫ (K.sc m).fromOpcycles
        rw [Category.id_comp, ShortComplex.p_fromOpcycles] }
  have _ : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 (K.sc m).cycles))
  have _ : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 (K.sc m).X₂))
  have _ : Mono φ₂.τ₃ := inferInstanceAs (Mono (K.sc m).fromOpcycles)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).mpr hmid

private lemma shortExact_fromOpcycles_pOpcycles (K : CochainComplex C ℕ) (m : ℕ)
    (hEx : K.ExactAt m) :
    (ShortComplex.mk (K.fromOpcycles m (m + 1)) (K.pOpcycles (m + 1))
      (by
        rw [← cancel_epi (K.pOpcycles m), HomologicalComplex.p_fromOpcycles_assoc,
          HomologicalComplex.d_pOpcycles, Limits.comp_zero])).ShortExact := by
  have hmono : Mono (K.fromOpcycles m (m + 1)) := mono_fromOpcycles_of_exactAt K m hEx
  have hExBase : (ShortComplex.mk (K.d m (m + 1)) (K.pOpcycles (m + 1))
      (K.d_pOpcycles m (m + 1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel m (m + 1) (by simp))
  let S₁ := ShortComplex.mk (K.d m (m + 1)) (K.pOpcycles (m + 1)) (K.d_pOpcycles m (m + 1))
  let S₂ := ShortComplex.mk (K.fromOpcycles m (m + 1)) (K.pOpcycles (m + 1))
    (by
      rw [← cancel_epi (K.pOpcycles m), HomologicalComplex.p_fromOpcycles_assoc,
        HomologicalComplex.d_pOpcycles, Limits.comp_zero])
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := K.pOpcycles m
      τ₂ := 𝟙 (K.X (m + 1))
      τ₃ := 𝟙 (K.opcycles (m + 1))
      comm₁₂ := by
        change K.pOpcycles m ≫ K.fromOpcycles m (m + 1) = K.d m (m + 1) ≫ 𝟙 _
        rw [Category.comp_id, HomologicalComplex.p_fromOpcycles]
      comm₂₃ := by
        change 𝟙 _ ≫ K.pOpcycles (m + 1) = K.pOpcycles (m + 1) ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp] }
  have _ : Epi φ.τ₁ := inferInstanceAs (Epi (K.pOpcycles m))
  have _ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X (m + 1))))
  have _ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 (K.opcycles (m + 1))))
  have hEx' : S₂.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hExBase
  exact ShortComplex.ShortExact.mk' hEx' hmono inferInstance

private lemma injective_cycles_and_opcycles_of_lt (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q) :
    ∀ m, m < r → Injective (K.cycles m) ∧ Injective (K.opcycles m) := by
  intro m
  induction m with
  | zero =>
    intro h0
    have hEx0 : K.ExactAt 0 := hEx 0 (Nat.ne_of_lt h0)
    have hZ0 : IsZero (K.cycles 0) := by
      rw [HomologicalComplex.exactAt_iff_isZero_homology] at hEx0
      have e : K.cycles 0 ≅ K.homology 0 := K.isoHomologyπ 0 0 (by simp) (by simp)
      exact hEx0.of_iso e
    have hInjZ0 : Injective (K.cycles 0) :=
      ⟨fun f ι _ ↦ ⟨0, hZ0.eq_of_tgt _ _⟩⟩
    have hSE := shortExact_cycles_opcycles K 0 hEx0
    let spl := hSE.splittingOfInjective
    exact ⟨hInjZ0, injective_of_splitEpi (K.pOpcycles 0) spl.s spl.s_g⟩
  | succ m ih =>
    intro hmr
    have hm : m < r := Nat.lt_of_succ_lt hmr
    have hInjOp_m : Injective (K.opcycles m) := (ih hm).2
    have hEx_m : K.ExactAt m := hEx m (Nat.ne_of_lt hm)
    have hEx_m1 : K.ExactAt (m + 1) := hEx (m + 1) (Nat.ne_of_lt hmr)
    have _ : IsIso (K.opcyclesToCycles m (m + 1)) :=
      isIso_opcyclesToCycles_of_exactAt K m hEx_m hEx_m1
    let e := asIso (K.opcyclesToCycles m (m + 1))
    have hInjZ : Injective (K.cycles (m + 1)) :=
      injective_of_splitEpi e.hom e.inv e.inv_hom_id
    have hSE := shortExact_cycles_opcycles K (m + 1) hEx_m1
    let spl := hSE.splittingOfInjective
    exact ⟨hInjZ, injective_of_splitEpi (K.pOpcycles (m + 1)) spl.s spl.s_g⟩

/-- In a complex `K` of injective objects exact outside degree `r`, `K.opcycles r` is injective. -/
theorem injective_opcycles_of_exactAt_ne (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q) :
    Injective (K.opcycles r) := by
  cases r with
  | zero =>
    let e : K.X 0 ≅ K.opcycles 0 := K.pOpcyclesIso 0 0 (by simp) (by simp)
    exact injective_of_splitEpi e.hom e.inv e.inv_hom_id
  | succ m =>
    have hInjOp_m : Injective (K.opcycles m) :=
      (injective_cycles_and_opcycles_of_lt K (m + 1) hInj hEx m (Nat.lt_succ_self m)).2
    have hSE := shortExact_fromOpcycles_pOpcycles K m (hEx m (Nat.ne_of_lt (Nat.lt_succ_self m)))
    let spl := hSE.splittingOfInjective
    exact injective_of_splitEpi (K.pOpcycles (m + 1)) spl.s spl.s_g

/-- The shifted truncation `K.opcycles r → K^{r+1} → K^{r+2} → ⋯` of a cochain complex `K`. -/
@[expose] def shiftTrunc (K : CochainComplex C ℕ) (r : ℕ) : CochainComplex C ℕ :=
  CochainComplex.of
    (fun p ↦ match p with
      | 0 => K.opcycles r
      | p + 1 => K.X (r + (p + 1)))
    (fun p ↦ match p with
      | 0 => K.fromOpcycles r (r + 1)
      | p + 1 => K.d (r + (p + 1)) (r + (p + 2)))
    (fun p ↦ by
      cases p with
      | zero =>
        rw [← cancel_epi (K.pOpcycles r), HomologicalComplex.p_fromOpcycles_assoc,
          K.d_comp_d, Limits.comp_zero]
      | succ p => exact K.d_comp_d _ _ _)

/-- The canonical augmentation `K.homology r ⟶ (shiftTrunc K r).X 0 = K.opcycles r`. -/
@[expose] def shiftTruncι (K : CochainComplex C ℕ) (r : ℕ) :
    K.homology r ⟶ (shiftTrunc K r).X 0 :=
  K.homologyι r

@[simp]
theorem shiftTrunc_X_zero (K : CochainComplex C ℕ) (r : ℕ) :
    (shiftTrunc K r).X 0 = K.opcycles r :=
  rfl

@[simp]
theorem shiftTrunc_X_succ (K : CochainComplex C ℕ) (r p : ℕ) :
    (shiftTrunc K r).X (p + 1) = K.X (r + (p + 1)) :=
  rfl

@[simp]
theorem shiftTrunc_d_zero_one (K : CochainComplex C ℕ) (r : ℕ) :
    (shiftTrunc K r).d 0 1 = K.fromOpcycles r (r + 1) := by
  dsimp only [shiftTrunc]
  exact CochainComplex.of_d _ _ 0

@[simp]
theorem shiftTrunc_d_succ (K : CochainComplex C ℕ) (r p : ℕ) :
    (shiftTrunc K r).d (p + 1) (p + 2) = K.d (r + (p + 1)) (r + (p + 2)) := by
  dsimp only [shiftTrunc]
  exact CochainComplex.of_d _ _ (p + 1)

private lemma shiftTruncι_mono (K : CochainComplex C ℕ) (r : ℕ) : Mono (shiftTruncι K r) :=
  inferInstanceAs (Mono (K.homologyι r))

private lemma shiftTruncι_comp_d (K : CochainComplex C ℕ) (r : ℕ) :
    shiftTruncι K r ≫ (shiftTrunc K r).d 0 1 = 0 := by
  rw [shiftTrunc_d_zero_one]
  exact K.homologyι_comp_fromOpcycles r (r + 1)

private lemma shiftTruncι_exact (K : CochainComplex C ℕ) (r : ℕ) :
    (ShortComplex.mk (shiftTruncι K r) ((shiftTrunc K r).d 0 1)
      (shiftTruncι_comp_d K r)).Exact := by
  have h : ShortComplex.mk (shiftTruncι K r) ((shiftTrunc K r).d 0 1) (shiftTruncι_comp_d K r) =
      ShortComplex.mk (K.homologyι r) (K.fromOpcycles r (r + 1))
        (K.homologyι_comp_fromOpcycles r (r + 1)) := by
    congr 1; exact shiftTrunc_d_zero_one K r
  rw [h]
  exact ShortComplex.exact_of_f_is_kernel _ (K.homologyIsKernel r (r + 1) (by simp))

private lemma shiftTrunc_exactAt_succ (K : CochainComplex C ℕ) (r : ℕ)
    (hEx : ∀ q, q ≠ r → K.ExactAt q) (j : ℕ) :
    (shiftTrunc K r).ExactAt (j + 1) := by
  have hKj : K.ExactAt (r + (j + 1)) := hEx (r + (j + 1)) (by omega)
  cases j with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
    rw [HomologicalComplex.exactAt_iff' _ r (r + 1) (r + 2) (by simp) (by simp)] at hKj
    let φ : K.sc' r (r + 1) (r + 2) ⟶ (shiftTrunc K r).sc' 0 1 2 :=
      { τ₁ := K.pOpcycles r
        τ₂ := 𝟙 (K.X (r + 1))
        τ₃ := 𝟙 (K.X (r + 2))
        comm₁₂ := by
          change K.pOpcycles r ≫ (shiftTrunc K r).d 0 1 = K.d r (r + 1) ≫ 𝟙 _
          rw [Category.comp_id, shiftTrunc_d_zero_one]
          exact HomologicalComplex.p_fromOpcycles K r (r + 1)
        comm₂₃ := by
          change 𝟙 _ ≫ (shiftTrunc K r).d 1 2 = K.d (r + 1) (r + 2) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, shiftTrunc_d_succ] }
    have _ : Epi φ.τ₁ := inferInstanceAs (Epi (K.pOpcycles r))
    have _ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X (r + 1))))
    have _ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 (K.X (r + 2))))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hKj
  | succ j =>
    rw [HomologicalComplex.exactAt_iff' _ (j + 1) (j + 2) (j + 3) (by simp) (by simp)]
    rw [HomologicalComplex.exactAt_iff' _ (r + (j + 1)) (r + (j + 2)) (r + (j + 3))
      (ComplexShape.prev_eq' _ (by simp only [ComplexShape.up_Rel]; omega))
      (ComplexShape.next_eq' _ (by simp only [ComplexShape.up_Rel]; omega))] at hKj
    let e : K.sc' (r + (j + 1)) (r + (j + 2)) (r + (j + 3)) ≅
        (shiftTrunc K r).sc' (j + 1) (j + 2) (j + 3) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change 𝟙 _ ≫ (shiftTrunc K r).d (j + 1) (j + 2) = K.d (r + (j + 1)) (r + (j + 2)) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, shiftTrunc_d_succ])
        (by
          change 𝟙 _ ≫ (shiftTrunc K r).d (j + 2) (j + 3) = K.d (r + (j + 2)) (r + (j + 3)) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, shiftTrunc_d_succ])
    exact (ShortComplex.exact_iff_of_iso e).mp hKj

private lemma shiftTrunc_injective (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q) (j : ℕ) :
    Injective ((shiftTrunc K r).X j) := by
  cases j with
  | zero => exact injective_opcycles_of_exactAt_ne K r hInj hEx
  | succ j => exact hInj (r + (j + 1))

private lemma exact_of_f_eq_zero_of_mono_g {D : Type*} [Category D] [Abelian D]
    (S : ShortComplex D) (hf : S.f = 0) [Mono S.g] : S.Exact := by
  rw [ShortComplex.exact_iff_mono_fromOpcycles]
  have _ : IsIso S.pOpcycles := ShortComplex.isIso_pOpcycles S hf
  have h : S.fromOpcycles = inv S.pOpcycles ≫ S.g := by
    rw [← ShortComplex.p_fromOpcycles, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- For any additive functor `G : C ⥤ AddCommGrpCat`, `H^q(G(K)) = 0` for all `q < r`. -/
theorem subsingleton_homology_map_of_lt (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] (q : ℕ) (hq : q < r) :
    Subsingleton (((G.mapHomologicalComplex _).obj K).homology q) := by
  have hGK_ex : ((G.mapHomologicalComplex _).obj K).ExactAt q := by
    cases q with
    | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)]
      have hEx0 : K.ExactAt 0 := hEx 0 (Nat.ne_of_lt hq)
      have hSE0 := shortExact_fromOpcycles_pOpcycles K 0 hEx0
      have _ : Injective (K.opcycles 0) :=
        (injective_cycles_and_opcycles_of_lt K r hInj hEx 0 hq).2
      let spl0 := hSE0.splittingOfInjective
      have _ : Mono (G.map (K.fromOpcycles 0 1)) := (spl0.map G).shortExact.mono_f
      let e0 : K.X 0 ≅ K.opcycles 0 := K.pOpcyclesIso 0 0 (by simp) (by simp)
      have _ : IsIso (G.map (K.pOpcycles 0)) := by
        change IsIso (G.map e0.hom); infer_instance
      have hmono0 : Mono (G.map (K.d 0 1)) := by
        rw [← HomologicalComplex.p_fromOpcycles, G.map_comp]
        infer_instance
      have _ : Mono (((G.mapHomologicalComplex _).obj K).sc' 0 0 1).g := hmono0
      have hf : (((G.mapHomologicalComplex _).obj K).sc' 0 0 1).f = 0 := by simp
      exact exact_of_f_eq_zero_of_mono_g _ hf
    | succ q =>
      rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
      have hq' : q < r := Nat.lt_of_succ_lt hq
      have hEx_q : K.ExactAt q := hEx q (Nat.ne_of_lt hq')
      have hEx_q1 : K.ExactAt (q + 1) := hEx (q + 1) (Nat.ne_of_lt hq)
      have _ : Injective (K.opcycles q) :=
        (injective_cycles_and_opcycles_of_lt K r hInj hEx q hq').2
      have _ : Injective (K.cycles q) :=
        (injective_cycles_and_opcycles_of_lt K r hInj hEx q hq').1
      have _ : Injective (K.cycles (q + 1)) :=
        (injective_cycles_and_opcycles_of_lt K r hInj hEx (q + 1) hq).1
      have _ : Injective (K.opcycles (q + 1)) :=
        (injective_cycles_and_opcycles_of_lt K r hInj hEx (q + 1) hq).2
      have _ : IsIso (K.opcyclesToCycles q (q + 1)) :=
        isIso_opcyclesToCycles_of_exactAt K q hEx_q hEx_q1
      let splA := (shortExact_cycles_opcycles K q hEx_q).splittingOfInjective
      let splB := (shortExact_cycles_opcycles K (q + 1) hEx_q1).splittingOfInjective
      let splC := (shortExact_fromOpcycles_pOpcycles K (q + 1) hEx_q1).splittingOfInjective
      have _ : Epi (G.map (K.pOpcycles q)) := (splA.map G).shortExact.epi_g
      have _ : Mono (G.map (K.fromOpcycles (q + 1) (q + 2))) :=
        (splC.map G).shortExact.mono_f
      let SB : ShortComplex C := ShortComplex.mk (K.iCycles (q + 1)) (K.pOpcycles (q + 1))
        (by
          change (K.sc (q + 1)).iCycles ≫ (K.sc (q + 1)).pOpcycles = 0
          exact (ShortComplex.exact_iff_iCycles_pOpcycles_zero (K.sc (q + 1))).mp hEx_q1)
      have hSB_G : (SB.map G).Exact := (splB.map G).shortExact.exact
      let Smid : ShortComplex AddCommGrpCat.{t} :=
        ShortComplex.mk (G.map (K.iCycles (q + 1))) (G.map (K.d (q + 1) (q + 2)))
          (by rw [← G.map_comp, HomologicalComplex.iCycles_d, G.map_zero])
      let φ₂ : SB.map G ⟶ Smid :=
        { τ₁ := 𝟙 (G.obj (K.cycles (q + 1)))
          τ₂ := 𝟙 (G.obj (K.X (q + 1)))
          τ₃ := G.map (K.fromOpcycles (q + 1) (q + 2))
          comm₁₂ := by
            change 𝟙 _ ≫ G.map (K.iCycles (q + 1)) = G.map (K.iCycles (q + 1)) ≫ 𝟙 _
            rw [Category.comp_id, Category.id_comp]
          comm₂₃ := by
            change 𝟙 _ ≫ G.map (K.d (q + 1) (q + 2)) =
              G.map (K.pOpcycles (q + 1)) ≫ G.map (K.fromOpcycles (q + 1) (q + 2))
            rw [Category.id_comp, ← G.map_comp, HomologicalComplex.p_fromOpcycles] }
      have _ : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 (G.obj (K.cycles (q + 1)))))
      have _ : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 (G.obj (K.X (q + 1)))))
      have _ : Mono φ₂.τ₃ := inferInstanceAs (Mono (G.map (K.fromOpcycles (q + 1) (q + 2))))
      have hSmid : Smid.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).mp hSB_G
      let φ₁ : ((G.mapHomologicalComplex _).obj K).sc' q (q + 1) (q + 2) ⟶ Smid :=
        { τ₁ := G.map (K.pOpcycles q ≫ K.opcyclesToCycles q (q + 1))
          τ₂ := 𝟙 (G.obj (K.X (q + 1)))
          τ₃ := 𝟙 (G.obj (K.X (q + 2)))
          comm₁₂ := by
            change G.map (K.pOpcycles q ≫ K.opcyclesToCycles q (q + 1)) ≫
                G.map (K.iCycles (q + 1)) = G.map (K.d q (q + 1)) ≫ 𝟙 _
            rw [Category.comp_id, ← G.map_comp, Category.assoc,
              HomologicalComplex.opcyclesToCycles_iCycles, HomologicalComplex.p_fromOpcycles]
          comm₂₃ := by
            change 𝟙 _ ≫ G.map (K.d (q + 1) (q + 2)) = G.map (K.d (q + 1) (q + 2)) ≫ 𝟙 _
            rw [Category.comp_id, Category.id_comp] }
      have _ : Epi φ₁.τ₁ := by
        change Epi (G.map (K.pOpcycles q ≫ K.opcyclesToCycles q (q + 1)))
        rw [G.map_comp]; infer_instance
      have _ : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 (G.obj (K.X (q + 1)))))
      have _ : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 (G.obj (K.X (q + 2)))))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).mpr hSmid
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hGK_ex
  exact ⟨fun x y ↦ by
    have h0 : ∀ z : ((G.mapHomologicalComplex _).obj K).homology q, z = 0 := fun z ↦ by
      have hz := ConcreteCategory.congr_hom (hGK_ex.eq_of_src (𝟙 _) 0) z
      simpa using hz
    rw [h0 x, h0 y]⟩

private def shiftTruncHomZero (K : CochainComplex C ℕ) (r : ℕ)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] :
    ((G.mapHomologicalComplex _).obj K).sc' (r - 1) r (r + 1) ⟶
      ((G.mapHomologicalComplex _).obj (shiftTrunc K r)).sc' 0 0 1 where
  τ₁ := 0
  τ₂ := G.map (K.pOpcycles r)
  τ₃ := 𝟙 (G.obj (K.X (r + 1)))
  comm₁₂ := by
    change 0 ≫ G.map ((shiftTrunc K r).d 0 0) =
      G.map (K.d (r - 1) r) ≫ G.map (K.pOpcycles r)
    rw [Limits.zero_comp, ← G.map_comp, HomologicalComplex.d_pOpcycles, G.map_zero]
    rfl
  comm₂₃ := by
    change G.map (K.pOpcycles r) ≫ G.map ((shiftTrunc K r).d 0 1) =
      G.map (K.d r (r + 1)) ≫ 𝟙 _
    rw [Category.comp_id, shiftTrunc_d_zero_one]
    change G.map (K.pOpcycles r) ≫ G.map (K.fromOpcycles r (r + 1)) = G.map (K.d r (r + 1))
    rw [← G.map_comp, HomologicalComplex.p_fromOpcycles]

private def shiftTruncHomOne (K : CochainComplex C ℕ) (r : ℕ)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] :
    ((G.mapHomologicalComplex _).obj K).sc' r (r + 1) (r + 2) ⟶
      ((G.mapHomologicalComplex _).obj (shiftTrunc K r)).sc' 0 1 2 where
  τ₁ := G.map (K.pOpcycles r)
  τ₂ := 𝟙 (G.obj (K.X (r + 1)))
  τ₃ := 𝟙 (G.obj (K.X (r + 2)))
  comm₁₂ := by
    change G.map (K.pOpcycles r) ≫ G.map ((shiftTrunc K r).d 0 1) =
      G.map (K.d r (r + 1)) ≫ 𝟙 _
    rw [Category.comp_id, shiftTrunc_d_zero_one]
    change G.map (K.pOpcycles r) ≫ G.map (K.fromOpcycles r (r + 1)) = G.map (K.d r (r + 1))
    rw [← G.map_comp, HomologicalComplex.p_fromOpcycles]
  comm₂₃ := by
    change 𝟙 _ ≫ G.map ((shiftTrunc K r).d 1 2) = G.map (K.d (r + 1) (r + 2)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, shiftTrunc_d_succ]
    rfl

private def shiftTruncIsoSucc (K : CochainComplex C ℕ) (r : ℕ)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] (p : ℕ) :
    ((G.mapHomologicalComplex _).obj K).sc' (r + (p + 1)) (r + (p + 2)) (r + (p + 3)) ≅
      ((G.mapHomologicalComplex _).obj (shiftTrunc K r)).sc' (p + 1) (p + 2) (p + 3) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ G.map ((shiftTrunc K r).d (p + 1) (p + 2)) =
        G.map (K.d (r + (p + 1)) (r + (p + 2))) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, shiftTrunc_d_succ]
      rfl)
    (by
      change 𝟙 _ ≫ G.map ((shiftTrunc K r).d (p + 2) (p + 3)) =
        G.map (K.d (r + (p + 2)) (r + (p + 3))) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, shiftTrunc_d_succ]
      rfl)

private lemma isIso_of_bijective_ab {A B : AddCommGrpCat.{t}} (f : A ⟶ B)
    (hf : Function.Bijective f) : IsIso f := by
  have _ : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr hf.1
  have _ : Epi f := (AddCommGrpCat.epi_iff_surjective f).mpr hf.2
  exact isIso_of_mono_of_epi f

private lemma epi_and_exact_pOpcycles_map (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] :
    Epi (G.map (K.pOpcycles r)) ∧
      (∀ (r' : ℕ), r = r' + 1 →
        (ShortComplex.mk (G.map (K.d r' (r' + 1))) (G.map (K.pOpcycles (r' + 1)))
          (by rw [← G.map_comp, HomologicalComplex.d_pOpcycles, G.map_zero])).Exact) := by
  cases r with
  | zero =>
    let e0 : K.X 0 ≅ K.opcycles 0 := K.pOpcyclesIso 0 0 (by simp) (by simp)
    have _ : IsIso (G.map (K.pOpcycles 0)) := by
      change IsIso (G.map e0.hom); infer_instance
    exact ⟨inferInstance, fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
  | succ m =>
    have hEx_m : K.ExactAt m := hEx m (Nat.ne_of_lt (Nat.lt_succ_self m))
    have _ : Injective (K.cycles m) :=
      (injective_cycles_and_opcycles_of_lt K (m + 1) hInj hEx m (Nat.lt_succ_self m)).1
    have _ : Injective (K.opcycles m) :=
      (injective_cycles_and_opcycles_of_lt K (m + 1) hInj hEx m (Nat.lt_succ_self m)).2
    let splA := (shortExact_cycles_opcycles K m hEx_m).splittingOfInjective
    let splB := (shortExact_fromOpcycles_pOpcycles K m hEx_m).splittingOfInjective
    refine ⟨(splB.map G).shortExact.epi_g, fun r' hr' ↦ ?_⟩
    obtain rfl : r' = m := Nat.succ.inj hr'.symm
    have _ : Epi (G.map (K.pOpcycles r')) := (splA.map G).shortExact.epi_g
    let S₁ : ShortComplex AddCommGrpCat.{t} :=
      ShortComplex.mk (G.map (K.d r' (r' + 1))) (G.map (K.pOpcycles (r' + 1)))
        (by rw [← G.map_comp, HomologicalComplex.d_pOpcycles, G.map_zero])
    let S₂ : ShortComplex AddCommGrpCat.{t} :=
      (ShortComplex.mk (K.fromOpcycles r' (r' + 1)) (K.pOpcycles (r' + 1))
        (by
          rw [← cancel_epi (K.pOpcycles r'), HomologicalComplex.p_fromOpcycles_assoc,
            HomologicalComplex.d_pOpcycles, Limits.comp_zero])).map G
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := G.map (K.pOpcycles r')
        τ₂ := 𝟙 (G.obj (K.X (r' + 1)))
        τ₃ := 𝟙 (G.obj (K.opcycles (r' + 1)))
        comm₁₂ := by
          change G.map (K.pOpcycles r') ≫ G.map (K.fromOpcycles r' (r' + 1)) =
            G.map (K.d r' (r' + 1)) ≫ 𝟙 _
          rw [Category.comp_id, ← G.map_comp, HomologicalComplex.p_fromOpcycles]
        comm₂₃ := by
          change 𝟙 _ ≫ G.map (K.pOpcycles (r' + 1)) = G.map (K.pOpcycles (r' + 1)) ≫ 𝟙 _
          rw [Category.comp_id, Category.id_comp] }
    have _ : Epi φ.τ₁ := inferInstanceAs (Epi (G.map (K.pOpcycles r')))
    have _ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (G.obj (K.X (r' + 1)))))
    have _ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 (G.obj (K.opcycles (r' + 1)))))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (splB.map G).shortExact.exact

private lemma isIso_homologyMap_shiftTruncHomZero (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] :
    IsIso (ShortComplex.homologyMap (shiftTruncHomZero K r G)) := by
  let GK := (G.mapHomologicalComplex _).obj K
  let GL := (G.mapHomologicalComplex _).obj (shiftTrunc K r)
  let S₁ := GK.sc' (r - 1) r (r + 1)
  let S₂ := GL.sc' 0 0 1
  let φ := shiftTruncHomZero K r G
  have hpi := epi_and_exact_pOpcycles_map K r hInj hEx G
  apply isIso_of_bijective_ab
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective S₁.homologyπ).mp inferInstance x
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply] at hx
    have hzero : S₂.iCycles (ShortComplex.cyclesMap φ c) = 0 := by
      have hS2f : S₂.f = 0 := by
        change G.map ((shiftTrunc K r).d 0 0) = 0
        rw [HomologicalComplex.shape _ _ _ (by simp), G.map_zero]
      have _ : IsIso S₂.homologyπ := ShortComplex.isIso_homologyπ S₂ hS2f
      have h0 : ShortComplex.cyclesMap φ c = 0 :=
        (AddCommGrpCat.mono_iff_injective S₂.homologyπ).mp inferInstance (by simpa using hx)
      rw [h0, map_zero]
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i,
      ConcreteCategory.comp_apply] at hzero
    have hgp : G.map (K.pOpcycles r) (S₁.iCycles c) = 0 := hzero
    cases r with
    | zero =>
      let e0 : K.X 0 ≅ K.opcycles 0 := K.pOpcyclesIso 0 0 (by simp) (by simp)
      have _ : IsIso (G.map (K.pOpcycles 0)) := by
        change IsIso (G.map e0.hom); infer_instance
      have hci : S₁.iCycles c = 0 :=
        (AddCommGrpCat.mono_iff_injective (G.map (K.pOpcycles 0))).mp inferInstance
          (hgp.trans (map_zero _).symm)
      have hc0 : c = 0 :=
        (AddCommGrpCat.mono_iff_injective S₁.iCycles).mp inferInstance
          (hci.trans (map_zero _).symm)
      rw [hc0, map_zero]
    | succ m =>
      have hexm := hpi.2 m rfl
      rw [ShortComplex.ab_exact_iff] at hexm
      obtain ⟨w, hw⟩ := hexm (S₁.iCycles c) hgp
      have hbd : S₁.toCycles w = c := by
        apply (AddCommGrpCat.mono_iff_injective S₁.iCycles).mp inferInstance
        rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i]
        exact hw
      rw [← hbd, ← ConcreteCategory.comp_apply, ShortComplex.toCycles_comp_homologyπ]
      rfl
  · intro y
    obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective S₂.homologyπ).mp inferInstance y
    have hc : G.map (K.fromOpcycles r (r + 1)) (S₂.iCycles c) = 0 := by
      have h0 := ConcreteCategory.congr_hom S₂.iCycles_g c
      change G.map ((shiftTrunc K r).d 0 1) (S₂.iCycles c) = 0 at h0
      rwa [shiftTrunc_d_zero_one] at h0
    have hepi := (AddCommGrpCat.epi_iff_surjective (G.map (K.pOpcycles r))).mp hpi.1
    obtain ⟨x, hx⟩ := hepi (S₂.iCycles c)
    have hxd : G.map (K.d r (r + 1)) x = 0 := by
      rw [← HomologicalComplex.p_fromOpcycles, G.map_comp]
      change G.map (K.fromOpcycles r (r + 1)) (G.map (K.pOpcycles r) x) = 0
      rw [hx, hc]
    let mx : AddCommGrpCat.of (ULift.{t} ℤ) ⟶ S₁.X₂ :=
      AddCommGrpCat.ofHom
        { toFun := fun n ↦ n.down • x
          map_zero' := zero_zsmul x
          map_add' := fun a b ↦ add_zsmul x a.down b.down }
    have hmx : mx ≫ S₁.g = 0 := by
      ext n
      change G.map (K.d r (r + 1)) (n.down • x) = 0
      rw [map_zsmul, hxd, smul_zero]
    let cx : S₁.cycles := (S₁.liftCycles mx hmx) (ULift.up 1)
    refine ⟨S₁.homologyπ cx, ?_⟩
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective S₂.iCycles).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply]
    have hcx : S₁.iCycles cx = x := by
      have h := ConcreteCategory.congr_hom (S₁.liftCycles_i mx hmx) (ULift.up (1 : ℤ))
      change S₁.iCycles cx = (1 : ℤ) • x at h
      simpa using h
    change G.map (K.pOpcycles r) (S₁.iCycles cx) = S₂.iCycles c
    rw [hcx]
    exact hx

private lemma isIso_homologyMap_shiftTruncHomOne (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] :
    IsIso (ShortComplex.homologyMap (shiftTruncHomOne K r G)) := by
  let GK := (G.mapHomologicalComplex _).obj K
  let GL := (G.mapHomologicalComplex _).obj (shiftTrunc K r)
  let S₁ := GK.sc' r (r + 1) (r + 2)
  let S₂ := GL.sc' 0 1 2
  let φ := shiftTruncHomOne K r G
  have hpi := epi_and_exact_pOpcycles_map K r hInj hEx G
  apply isIso_of_bijective_ab
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective S₁.homologyπ).mp inferInstance x
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply] at hx
    have hS2ex : (ShortComplex.mk S₂.toCycles S₂.homologyπ S₂.toCycles_comp_homologyπ).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ S₂.homologyIsCokernel
    obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).mp hS2ex (ShortComplex.cyclesMap φ c) hx
    have hepi := (AddCommGrpCat.epi_iff_surjective (G.map (K.pOpcycles r))).mp hpi.1
    obtain ⟨u, hu⟩ := hepi w
    have hbd : S₁.toCycles u = c := by
      apply (AddCommGrpCat.mono_iff_injective S₁.iCycles).mp inferInstance
      rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i]
      have h1 := congrArg S₂.iCycles hw
      rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i,
        ← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i,
        ConcreteCategory.comp_apply] at h1
      change G.map ((shiftTrunc K r).d 0 1) w = S₁.iCycles c at h1
      rw [shiftTrunc_d_zero_one] at h1
      change G.map (K.d r (r + 1)) u = S₁.iCycles c
      rw [← HomologicalComplex.p_fromOpcycles, G.map_comp]
      change G.map (K.fromOpcycles r (r + 1)) (G.map (K.pOpcycles r) u) = S₁.iCycles c
      rw [hu]
      exact h1
    rw [← hbd, ← ConcreteCategory.comp_apply, ShortComplex.toCycles_comp_homologyπ]
    rfl
  · intro y
    obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective S₂.homologyπ).mp inferInstance y
    let x : G.obj (K.X (r + 1)) := S₂.iCycles c
    have hc : G.map (K.d (r + 1) (r + 2)) x = 0 := by
      have h0 := ConcreteCategory.congr_hom S₂.iCycles_g c
      change G.map ((shiftTrunc K r).d 1 2) x = 0 at h0
      rwa [shiftTrunc_d_succ] at h0
    let mx : AddCommGrpCat.of (ULift.{t} ℤ) ⟶ S₁.X₂ :=
      AddCommGrpCat.ofHom
        { toFun := fun n ↦ n.down • x
          map_zero' := zero_zsmul x
          map_add' := fun a b ↦ add_zsmul x a.down b.down }
    have hmx : mx ≫ S₁.g = 0 := by
      ext n
      change G.map (K.d (r + 1) (r + 2)) (n.down • x) = 0
      rw [map_zsmul, hc, smul_zero]
    let cx : S₁.cycles := (S₁.liftCycles mx hmx) (ULift.up 1)
    refine ⟨S₁.homologyπ cx, ?_⟩
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective S₂.iCycles).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply]
    have hcx : S₁.iCycles cx = x := by
      have h := ConcreteCategory.congr_hom (S₁.liftCycles_i mx hmx) (ULift.up (1 : ℤ))
      change S₁.iCycles cx = (1 : ℤ) • x at h
      simpa using h
    change S₁.iCycles cx = x
    exact hcx

/-- Comparison isomorphism `H^{r + p}(G(K)) ≅ H^p(G(shiftTrunc K r))` for an additive functor
`G : C ⥤ AddCommGrpCat`. -/
def homologyShiftTruncIso (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] (p : ℕ) :
    ((G.mapHomologicalComplex _).obj K).homology (r + p) ≅
      ((G.mapHomologicalComplex _).obj (shiftTrunc K r)).homology p :=
  match p with
  | 0 =>
    have _ : IsIso (ShortComplex.homologyMap (shiftTruncHomZero K r G)) :=
      isIso_homologyMap_shiftTruncHomZero K r hInj hEx G
    ((G.mapHomologicalComplex _).obj K).homologyIsoSc' (r - 1) r (r + 1)
        (by cases r <;> simp) (by simp) ≪≫
      asIso (ShortComplex.homologyMap (shiftTruncHomZero K r G)) ≪≫
      (((G.mapHomologicalComplex _).obj (shiftTrunc K r)).homologyIsoSc' 0 0 1
        (by simp) (by simp)).symm
  | 1 =>
    have _ : IsIso (ShortComplex.homologyMap (shiftTruncHomOne K r G)) :=
      isIso_homologyMap_shiftTruncHomOne K r hInj hEx G
    ((G.mapHomologicalComplex _).obj K).homologyIsoSc' r (r + 1) (r + 2) (by simp) (by simp) ≪≫
      asIso (ShortComplex.homologyMap (shiftTruncHomOne K r G)) ≪≫
      (((G.mapHomologicalComplex _).obj (shiftTrunc K r)).homologyIsoSc' 0 1 2
        (by simp) (by simp)).symm
  | p + 2 =>
    ((G.mapHomologicalComplex _).obj K).homologyIsoSc' (r + (p + 1)) (r + (p + 2)) (r + (p + 3))
        (ComplexShape.prev_eq' _ (by simp only [ComplexShape.up_Rel]; omega))
        (ComplexShape.next_eq' _ (by simp only [ComplexShape.up_Rel]; omega)) ≪≫
      ShortComplex.homologyMapIso (shiftTruncIsoSucc K r G p) ≪≫
      (((G.mapHomologicalComplex _).obj (shiftTrunc K r)).homologyIsoSc' (p + 1) (p + 2) (p + 3)
        (by simp) (by simp)).symm

private lemma homologyIsoSc'_conj_naturality {K₁ K₂ L₁ L₂ : CochainComplex AddCommGrpCat.{t} ℕ}
    (fK : K₁ ⟶ K₂) (fL : L₁ ⟶ L₂)
    (i₁ j₁ k₁ i₂ j₂ k₂ : ℕ)
    (hi₁ : (ComplexShape.up ℕ).prev j₁ = i₁) (hk₁ : (ComplexShape.up ℕ).next j₁ = k₁)
    (hi₂ : (ComplexShape.up ℕ).prev j₂ = i₂) (hk₂ : (ComplexShape.up ℕ).next j₂ = k₂)
    (φ₁ : K₁.sc' i₁ j₁ k₁ ⟶ L₁.sc' i₂ j₂ k₂) (φ₂ : K₂.sc' i₁ j₁ k₁ ⟶ L₂.sc' i₂ j₂ k₂)
    (hcomm : φ₁ ≫ (HomologicalComplex.shortComplexFunctor' _ _ i₂ j₂ k₂).map fL =
      (HomologicalComplex.shortComplexFunctor' _ _ i₁ j₁ k₁).map fK ≫ φ₂) :
    ((K₁.homologyIsoSc' i₁ j₁ k₁ hi₁ hk₁).hom ≫ ShortComplex.homologyMap φ₁ ≫
        (L₁.homologyIsoSc' i₂ j₂ k₂ hi₂ hk₂).inv) ≫ HomologicalComplex.homologyMap fL j₂ =
      HomologicalComplex.homologyMap fK j₁ ≫
        ((K₂.homologyIsoSc' i₁ j₁ k₁ hi₁ hk₁).hom ≫ ShortComplex.homologyMap φ₂ ≫
          (L₂.homologyIsoSc' i₂ j₂ k₂ hi₂ hk₂).inv) := by
  have hK := HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom fK i₁ j₁ k₁ hi₁ hk₁
  have hL := HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom fL i₂ j₂ k₂ hi₂ hk₂
  have hL' : (L₁.homologyIsoSc' i₂ j₂ k₂ hi₂ hk₂).inv ≫ HomologicalComplex.homologyMap fL j₂ =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ i₂ j₂ k₂).map fL) ≫
        (L₂.homologyIsoSc' i₂ j₂ k₂ hi₂ hk₂).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr hL
  simp only [Category.assoc]
  rw [hL', reassoc_of% hK, ← Category.assoc (ShortComplex.homologyMap φ₁),
    ← ShortComplex.homologyMap_comp, hcomm, ShortComplex.homologyMap_comp, Category.assoc]

theorem homologyShiftTruncIso_naturality (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    {G G' : C ⥤ AddCommGrpCat.{t}} [G.Additive] [G'.Additive] (τ : G ⟶ G') (p : ℕ) :
    (homologyShiftTruncIso K r hInj hEx G p).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex τ _).app (shiftTrunc K r)) p =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app K) (r + p) ≫
        (homologyShiftTruncIso K r hInj hEx G' p).hom := by
  match p with
  | 0 =>
    refine homologyIsoSc'_conj_naturality
      ((NatTrans.mapHomologicalComplex τ _).app K)
      ((NatTrans.mapHomologicalComplex τ _).app (shiftTrunc K r))
      (r - 1) r (r + 1) 0 0 1 (by cases r <;> simp) (by simp) (by simp) (by simp)
      (shiftTruncHomZero K r G) (shiftTruncHomZero K r G') ?_
    refine ShortComplex.Hom.ext ?_ ?_ ?_
    · change 0 ≫ τ.app _ = τ.app _ ≫ 0
      rw [Limits.zero_comp, Limits.comp_zero]
    · exact τ.naturality (K.pOpcycles r)
    · change 𝟙 _ ≫ τ.app _ = τ.app _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  | 1 =>
    refine homologyIsoSc'_conj_naturality
      ((NatTrans.mapHomologicalComplex τ _).app K)
      ((NatTrans.mapHomologicalComplex τ _).app (shiftTrunc K r))
      r (r + 1) (r + 2) 0 1 2 (by simp) (by simp) (by simp) (by simp)
      (shiftTruncHomOne K r G) (shiftTruncHomOne K r G') ?_
    refine ShortComplex.Hom.ext ?_ ?_ ?_
    · exact τ.naturality (K.pOpcycles r)
    · change 𝟙 _ ≫ τ.app _ = τ.app _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · change 𝟙 _ ≫ τ.app _ = τ.app _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  | p + 2 =>
    refine homologyIsoSc'_conj_naturality
      ((NatTrans.mapHomologicalComplex τ _).app K)
      ((NatTrans.mapHomologicalComplex τ _).app (shiftTrunc K r))
      (r + (p + 1)) (r + (p + 2)) (r + (p + 3)) (p + 1) (p + 2) (p + 3)
      (ComplexShape.prev_eq' _ (by simp only [ComplexShape.up_Rel]; omega))
      (ComplexShape.next_eq' _ (by simp only [ComplexShape.up_Rel]; omega)) (by simp) (by simp)
      (shiftTruncIsoSucc K r G p).hom (shiftTruncIsoSucc K r G' p).hom ?_
    refine ShortComplex.Hom.ext ?_ ?_ ?_
    · change 𝟙 _ ≫ τ.app _ = τ.app _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · change 𝟙 _ ≫ τ.app _ = τ.app _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · change 𝟙 _ ≫ τ.app _ = τ.app _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]

/-- **Split-injective-resolution collapsing equivalence**: if `K : CochainComplex C ℕ` has
injective terms and is exact outside degree `r`, then for any additive functor
`G : C ⥤ AddCommGrpCat` corepresented by `P`,
`Ext^p(P, K.homology r) ≃+ H^{r + p}(G(K))`. -/
def extAddEquivHomologyShift [HasExt.{w} C] (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    (P : C) (G : C ⥤ AddCommGrpCat.{t}) [G.Additive]
    (R : (G ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P) (p : ℕ) :
    Abelian.Ext.{w} P (K.homology r) p ≃+
      ((G.mapHomologicalComplex _).obj K).homology (r + p) :=
  let _ : Mono (shiftTruncι K r) := shiftTruncι_mono K r
  let hP : ∀ j k, Subsingleton (Abelian.Ext.{w} P ((shiftTrunc K r).X j) (k + 1)) := fun j k ↦
    @Abelian.Ext.subsingleton_of_injective _ _ _ _ P ((shiftTrunc K r).X j)
      (shiftTrunc_injective K r hInj hEx j) k
  (CochainComplex.extAddEquivHomologyOfResolution (K := shiftTrunc K r) (shiftTruncι K r)
      (shiftTruncι_comp_d K r) (shiftTruncι_exact K r)
      (shiftTrunc_exactAt_succ K r hEx) hP G R p).trans
    (homologyShiftTruncIso K r hInj hEx G p).symm.addCommGroupIsoToAddEquiv

theorem extAddEquivHomologyShift_naturality [HasExt.{w} C] (K : CochainComplex C ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    {P P' : C} (a : P' ⟶ P)
    {G G' : C ⥤ AddCommGrpCat.{t}} [G.Additive] [G'.Additive]
    (R : (G ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P)
    (R' : (G' ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P')
    (τ : G ⟶ G') (hτ : ∀ {Y : C} (f : P ⟶ Y), R'.homEquiv (a ≫ f) = τ.app Y (R.homEquiv f))
    (p : ℕ) (x : Abelian.Ext.{w} P (K.homology r) p) :
    extAddEquivHomologyShift K r hInj hEx P' G' R' p ((Abelian.Ext.mk₀ a).comp x (zero_add p)) =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app K) (r + p)
        (extAddEquivHomologyShift K r hInj hEx P G R p x) := by
  let _ : Mono (shiftTruncι K r) := shiftTruncι_mono K r
  let hP : ∀ j k, Subsingleton (Abelian.Ext.{w} P ((shiftTrunc K r).X j) (k + 1)) := fun j k ↦
    @Abelian.Ext.subsingleton_of_injective _ _ _ _ P ((shiftTrunc K r).X j)
      (shiftTrunc_injective K r hInj hEx j) k
  let hP' : ∀ j k, Subsingleton (Abelian.Ext.{w} P' ((shiftTrunc K r).X j) (k + 1)) := fun j k ↦
    @Abelian.Ext.subsingleton_of_injective _ _ _ _ P' ((shiftTrunc K r).X j)
      (shiftTrunc_injective K r hInj hEx j) k
  dsimp only [extAddEquivHomologyShift, AddEquiv.trans_apply]
  rw [CochainComplex.extAddEquivHomologyOfResolution_naturality (K := shiftTrunc K r)
    (shiftTruncι K r) (shiftTruncι_comp_d K r) (shiftTruncι_exact K r)
    (shiftTrunc_exactAt_succ K r hEx) hP G R hP' a R' τ hτ p x]
  have hnat := homologyShiftTruncIso_naturality K r hInj hEx τ p
  have hinv : HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ _).app (shiftTrunc K r)) p ≫
      (homologyShiftTruncIso K r hInj hEx G' p).inv =
      (homologyShiftTruncIso K r hInj hEx G p).inv ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app K) (r + p) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    exact (Iso.eq_inv_comp _).mpr hnat
  exact ConcreteCategory.congr_hom hinv _

end SplitInjectiveCollapsing

end AlgebraicGeometry

end
