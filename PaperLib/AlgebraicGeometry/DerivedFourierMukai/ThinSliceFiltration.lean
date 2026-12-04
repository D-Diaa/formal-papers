module

public import PaperLib.AlgebraicGeometry.DerivedFourierMukai.ThinSliceSupport
public import PaperLib.AlgebraicGeometry.BridgelandStability.Tilting

/-!
# Thin-Slice Deformed Semistability, Harder–Narasimhan Filtrations, and Window Independence

Given a Bridgeland stability condition `σ₀ : BridgelandStabilitySpace D cl` on an essentially small
triangulated category `D` over a finite-dimensional real normed vector space `V` with discrete
charge lattice `Γ`, together with a deformed continuous linear functional `W : V →L[ℝ] ℂ` within
`thinDeformRadius σ₀ ε` of `σ₀.linearCharge`, this module develops thin-slice Harder–Narasimhan
filtration theory along intervals `(a, b]` of width `0 < b - a ≤ 7 / 8`
(Bridgeland, Lemmas 7.3–7.5):

1. Deformed semistability `IsThinDeformedSemistable`, thin slice object properties
   `thinDeformedSlice` and `deformedSliceObjProp`, isomorphism closure, zero-object membership, and
   shift equivariance `deformedSliceObjProp_shift`.
2. Comparison bounds `botPhase_topPhase_of_isThinDeformedSemistable` and interval containment
   `mem_sliceIoc_of_isThinDeformedSemistable` bounding the `σ₀`-extremal phases of any nonzero
   `(W, a, b)`-semistable object within `ε` of its lifted `W`-phase.
3. Phase-cut subobject and quotient stability lemmas `heart_subobject_mem_sliceIoc` and
   `heart_quotient_mem_sliceIoi` inside `(P.tStructure a).heart.FullSubcategory`.
4. Existence of Harder–Narasimhan triangle towers `exists_thin_harderNarasimhan` for
   `thinDeformedSlice σ₀ W a b` on every `X ∈ σ₀.slicing.sliceIoc a b` via finite lattice
   maximization and discrete real-part descent.
5. Window independence `thinDeformedSlice_iff_deformedSliceObjProp` identifying `(W, a, b)`
   semistable objects of phase `φ` with canonical `(W, φ - 1 / 4, φ + 1 / 4)`-semistable objects
   whenever `[φ - 1 / 4, φ + 1 / 4] ⊆ [a, b]` and `b - a ≤ 7 / 8`.

## Main declarations

- `CategoryTheory.Triangulated.IsThinDeformedSemistable`,
  `CategoryTheory.Triangulated.thinDeformedSlice`,
  `CategoryTheory.Triangulated.deformedSliceObjProp`,
  `CategoryTheory.Triangulated.deformedSliceObjProp_shift`.
- `CategoryTheory.Triangulated.botPhase_topPhase_of_isThinDeformedSemistable`,
  `CategoryTheory.Triangulated.mem_sliceIoc_of_isThinDeformedSemistable`.
- `CategoryTheory.Triangulated.heart_subobject_mem_sliceIoc`,
  `CategoryTheory.Triangulated.heart_quotient_mem_sliceIoi`.
- `CategoryTheory.Triangulated.exists_thin_harderNarasimhan`,
  `CategoryTheory.Triangulated.thinDeformedSlice_iff_deformedSliceObjProp`.
-/

@[expose] public section

universe w u₁ u uV

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

variable {D : Type u} [Category.{u₁} D] [EssentiallySmall.{w} D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

section ThinFiltration

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {cl : TauCeti.TriangulatedK0 D →+ V}

/-- Semistability of `X ∈ P₀((a, b])` with respect to `W` on the thin slice `(a, b]`. -/
def IsThinDeformedSemistable (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (a b : ℝ) (X : D) : Prop :=
  σ₀.slicing.sliceIoc a b X ∧
    ∀ ⦃A B : D⦄ (f : A ⟶ X) (g : X ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D →
      σ₀.slicing.sliceIoc a b A → σ₀.slicing.sliceIoc a b B →
      ¬ IsZero A → ¬ IsZero B →
      thinLiftedPhase W cl a b A ≤ thinLiftedPhase W cl a b B

omit [IsTriangulated D] in
/-- Definitional unfolding of `IsThinDeformedSemistable`. -/
theorem isThinDeformedSemistable_def (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (a b : ℝ) (X : D) :
    IsThinDeformedSemistable σ₀ W a b X =
      (σ₀.slicing.sliceIoc a b X ∧
        ∀ ⦃A B : D⦄ (f : A ⟶ X) (g : X ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D →
          σ₀.slicing.sliceIoc a b A → σ₀.slicing.sliceIoc a b B →
          ¬ IsZero A → ¬ IsZero B →
          thinLiftedPhase W cl a b A ≤ thinLiftedPhase W cl a b B) := rfl

/-- Deformed semistable slice predicate of phase `φ` inside `P₀((a, b])`. -/
def thinDeformedSlice (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (a b φ : ℝ) : ObjectProperty D :=
  fun X ↦ IsZero X ∨ (¬ IsZero X ∧ IsThinDeformedSemistable σ₀ W a b X ∧
    thinLiftedPhase W cl a b X = φ)

omit [IsTriangulated D] in
/-- Definitional unfolding of `thinDeformedSlice`. -/
theorem thinDeformedSlice_def (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (a b φ : ℝ) (X : D) :
    thinDeformedSlice σ₀ W a b φ X =
      (IsZero X ∨ (¬ IsZero X ∧ IsThinDeformedSemistable σ₀ W a b X ∧
        thinLiftedPhase W cl a b X = φ)) := rfl

omit [IsTriangulated D] in
/-- Membership characterization for `thinDeformedSlice`. -/
@[simp]
theorem mem_thinDeformedSlice_iff (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (a b φ : ℝ) (X : D) :
    thinDeformedSlice σ₀ W a b φ X ↔
      IsZero X ∨ (¬ IsZero X ∧ IsThinDeformedSemistable σ₀ W a b X ∧
        thinLiftedPhase W cl a b X = φ) := Iff.rfl

/-- Canonical deformed semistable slice predicate of phase `φ` using `(φ - 1/4, φ + 1/4]`. -/
def deformedSliceObjProp (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (φ : ℝ) : ObjectProperty D :=
  thinDeformedSlice σ₀ W (φ - 1 / 4) (φ + 1 / 4) φ

omit [IsTriangulated D] in
/-- Definitional unfolding of `deformedSliceObjProp`. -/
theorem deformedSliceObjProp_def (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (φ : ℝ) (X : D) :
    deformedSliceObjProp σ₀ W φ X =
      thinDeformedSlice σ₀ W (φ - 1 / 4) (φ + 1 / 4) φ X := rfl

omit [IsTriangulated D] in
/-- Membership characterization for `deformedSliceObjProp`. -/
@[simp]
theorem mem_deformedSliceObjProp_iff (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (φ : ℝ) (X : D) :
    deformedSliceObjProp σ₀ W φ X ↔
      thinDeformedSlice σ₀ W (φ - 1 / 4) (φ + 1 / 4) φ X := Iff.rfl

/-- `thinDeformedSlice σ₀ W a b φ` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsThinDeformedSlice
    (σ₀ : BridgelandStabilitySpace D cl) (W : V →L[ℝ] ℂ) (a b φ : ℝ) :
    (thinDeformedSlice σ₀ W a b φ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    rcases h with h0 | ⟨hX, ⟨hmem, htri⟩, hph⟩
    · exact Or.inl (h0.of_iso e.symm)
    · have hph_eq : thinLiftedPhase W cl a b X = thinLiftedPhase W cl a b Y :=
        congr_arg (fun x ↦ (a + b) / 2 + (thinCenterRot a b * W (cl x)).arg / Real.pi)
          (TauCeti.TriangulatedK0.of_congr e)
      refine Or.inr ⟨fun hY ↦ hX (hY.of_iso e), ⟨(σ₀.slicing.sliceIoc a b).prop_of_iso e hmem,
        fun A B f g k hΔ hA hB hzA hzB ↦ ?_⟩, hph_eq.symm.trans hph⟩
      have hΔ' : Triangle.mk (f ≫ e.inv) (e.hom ≫ g) k ∈ distTriang D :=
        isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (Iso.refl A) e (Iso.refl B) (by simp) (by simp) (by simp))
      exact htri (f ≫ e.inv) (e.hom ≫ g) k hΔ' hA hB hzA hzB

/-- `thinDeformedSlice σ₀ W a b φ` contains zero objects. -/
instance instContainsZeroThinDeformedSlice
    (σ₀ : BridgelandStabilitySpace D cl) (W : V →L[ℝ] ℂ) (a b φ : ℝ) :
    (thinDeformedSlice σ₀ W a b φ).ContainsZero where
  exists_zero := ⟨0, isZero_zero D, Or.inl (isZero_zero D)⟩

/-- `deformedSliceObjProp σ₀ W φ` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsDeformedSliceObjProp
    (σ₀ : BridgelandStabilitySpace D cl) (W : V →L[ℝ] ℂ) (φ : ℝ) :
    (deformedSliceObjProp σ₀ W φ).IsClosedUnderIsomorphisms :=
  instIsClosedUnderIsomorphismsThinDeformedSlice σ₀ W (φ - 1 / 4) (φ + 1 / 4) φ

/-- `deformedSliceObjProp σ₀ W φ` contains zero objects. -/
instance instContainsZeroDeformedSliceObjProp
    (σ₀ : BridgelandStabilitySpace D cl) (W : V →L[ℝ] ℂ) (φ : ℝ) :
    (deformedSliceObjProp σ₀ W φ).ContainsZero :=
  instContainsZeroThinDeformedSlice σ₀ W (φ - 1 / 4) (φ + 1 / 4) φ

omit [IsTriangulated D] in
private lemma thinDeformedSlice_shift_imp (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (n : ℤ) (a b φ : ℝ) {X : D} (h : thinDeformedSlice σ₀ W a b φ X) :
    thinDeformedSlice σ₀ W (a + n) (b + n) (φ + n) (X⟦n⟧) := by
  rcases h with h0 | ⟨hX, ⟨hmem, htri⟩, hph⟩
  · exact Or.inl ((shiftFunctor D n).map_isZero h0)
  · refine Or.inr ⟨fun hZ ↦ hX (((shiftFunctor D (-n)).map_isZero hZ).of_iso
      ((shiftEquiv D n).unitIso.app X)), ⟨⟨(σ₀.slicing.sliceIoi_shift_iff n a X).mpr hmem.1,
      (σ₀.slicing.sliceIic_shift_iff n b X).mpr hmem.2⟩,
      fun A B f g k hΔ hA hB hzA hzB ↦ ?_⟩, ?_⟩
    · let T' := (Triangle.shiftFunctor D (-n)).obj (Triangle.mk f g k)
      have hT' : T' ∈ distTriang D := Triangle.shift_distinguished _ hΔ (-n)
      let uX : X ≅ T'.obj₂ := (shiftEquiv D n).unitIso.app X
      have hcomm₁ : (T'.mor₁ ≫ uX.inv) ≫ uX.hom = 𝟙 T'.obj₁ ≫ T'.mor₁ := by
        rw [Category.assoc, uX.inv_hom_id, Category.comp_id, Category.id_comp]
      have hcomm₂ : (uX.hom ≫ T'.mor₂) ≫ 𝟙 T'.obj₃ = uX.hom ≫ T'.mor₂ := by
        rw [Category.comp_id]
      have hΔ' : Triangle.mk (T'.mor₁ ≫ uX.inv) (uX.hom ≫ T'.mor₂) T'.mor₃ ∈ distTriang D :=
        isomorphic_distinguished _ hT' _
          (Triangle.isoMk _ _ (Iso.refl _) uX (Iso.refl _) hcomm₁ hcomm₂ (by simp))
      have ha_eq : (a + (n : ℝ)) + ((-n : ℤ) : ℝ) = a := by
        push_cast
        ring
      have hb_eq : (b + (n : ℝ)) + ((-n : ℤ) : ℝ) = b := by
        push_cast
        ring
      have hA_oi : σ₀.slicing.sliceIoi a (A⟦-n⟧) := by
        rw [← ha_eq]
        exact (σ₀.slicing.sliceIoi_shift_iff (-n) (a + n) A).mpr hA.1
      have hA_ic : σ₀.slicing.sliceIic b (A⟦-n⟧) := by
        rw [← hb_eq]
        exact (σ₀.slicing.sliceIic_shift_iff (-n) (b + n) A).mpr hA.2
      have hB_oi : σ₀.slicing.sliceIoi a (B⟦-n⟧) := by
        rw [← ha_eq]
        exact (σ₀.slicing.sliceIoi_shift_iff (-n) (a + n) B).mpr hB.1
      have hB_ic : σ₀.slicing.sliceIic b (B⟦-n⟧) := by
        rw [← hb_eq]
        exact (σ₀.slicing.sliceIic_shift_iff (-n) (b + n) B).mpr hB.2
      have hzA' : ¬ IsZero (A⟦-n⟧) := fun hZ ↦
        hzA (((shiftFunctor D n).map_isZero hZ).of_iso ((shiftEquiv D n).counitIso.symm.app A))
      have hzB' : ¬ IsZero (B⟦-n⟧) := fun hZ ↦
        hzB (((shiftFunctor D n).map_isZero hZ).of_iso ((shiftEquiv D n).counitIso.symm.app B))
      have hle : thinLiftedPhase W cl a b (A⟦-n⟧) ≤ thinLiftedPhase W cl a b (B⟦-n⟧) :=
        htri (T'.mor₁ ≫ uX.inv) (uX.hom ≫ T'.mor₂) T'.mor₃ hΔ'
          ⟨hA_oi, hA_ic⟩ ⟨hB_oi, hB_ic⟩ hzA' hzB'
      have hphA : thinLiftedPhase W cl a b (A⟦-n⟧) =
          thinLiftedPhase W cl (a + n) (b + n) A + (-n : ℤ) := by
        have h := thinLiftedPhase_shift W cl (a + n) (b + n) (-n) A
        rwa [ha_eq, hb_eq] at h
      have hphB : thinLiftedPhase W cl a b (B⟦-n⟧) =
          thinLiftedPhase W cl (a + n) (b + n) B + (-n : ℤ) := by
        have h := thinLiftedPhase_shift W cl (a + n) (b + n) (-n) B
        rwa [ha_eq, hb_eq] at h
      linarith [hle, hphA, hphB]
    · rw [thinLiftedPhase_shift, hph]

omit [IsTriangulated D] in
/-- Shift equivariance of `deformedSliceObjProp`: `X⟦n⟧ ∈ P_W(φ + n) ↔ X ∈ P_W(φ)`. -/
theorem deformedSliceObjProp_shift (σ₀ : BridgelandStabilitySpace D cl)
    (W : V →L[ℝ] ℂ) (n : ℤ) (φ : ℝ) (X : D) :
    deformedSliceObjProp σ₀ W (φ + n) (X⟦n⟧) ↔ deformedSliceObjProp σ₀ W φ X := by
  constructor
  · intro h
    have h' := thinDeformedSlice_shift_imp σ₀ W (-n) ((φ + n) - 1 / 4) ((φ + n) + 1 / 4) (φ + n) h
    have ha : (φ + (n : ℝ)) - 1 / 4 + ((-n : ℤ) : ℝ) = φ - 1 / 4 := by
      push_cast
      ring
    have hb : (φ + (n : ℝ)) + 1 / 4 + ((-n : ℤ) : ℝ) = φ + 1 / 4 := by
      push_cast
      ring
    have hc : (φ + (n : ℝ)) + ((-n : ℤ) : ℝ) = φ := by
      push_cast
      ring
    rw [ha, hb, hc] at h'
    exact (deformedSliceObjProp σ₀ W φ).prop_of_iso (((shiftEquiv D n).unitIso.app X).symm) h'
  · intro h
    have h' := thinDeformedSlice_shift_imp σ₀ W n (φ - 1 / 4) (φ + 1 / 4) φ h
    have ha : φ - 1 / 4 + (n : ℝ) = (φ + (n : ℝ)) - 1 / 4 := by ring
    have hb : φ + 1 / 4 + (n : ℝ) = (φ + (n : ℝ)) + 1 / 4 := by ring
    rwa [ha, hb] at h'

private def towerPrefix {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (k : ℕ) (hk : k ≤ T.length) :
    HarderNarasimhanTower slice (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) where
  length := k
  obj j := T.obj (Fin.castLE (Nat.succ_le_succ hk) j)
  grade j := T.grade (Fin.castLE hk j)
  phase j := T.phase (Fin.castLE hk j)
  isZero_zero := T.isZero_zero
  isoLast := Iso.refl _
  phase_strictAnti _ _ hij := T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
  grade_mem j := T.grade_mem (Fin.castLE hk j)
  not_isZero_grade j := T.not_isZero_grade (Fin.castLE hk j)
  mor₁ j := T.mor₁ (Fin.castLE hk j)
  mor₂ j := T.mor₂ (Fin.castLE hk j)
  mor₃ j := T.mor₃ (Fin.castLE hk j)
  distinguished j := T.distinguished (Fin.castLE hk j)

omit [EssentiallySmall.{w} D] in
private lemma tower_phase_mem_Ioc_of_sliceIoc (P : Slicing D) {a b : ℝ} {X : D}
    (hX : P.sliceIoc a b X) (T : HarderNarasimhanTower P.slice X) (i : Fin T.length) :
    a < T.phase i ∧ T.phase i ≤ b := by
  rcases hX with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
  refine ⟨?_, ?_⟩
  · rw [P.tower_phase_eq T T₁ i]
    exact hT₁ _
  · rw [P.tower_phase_eq T T₂ i]
    exact hT₂ _

/-- Extremal `σ₀`-phases of any nonzero `(W, a, b)`-semistable object lie within `ε` of its
lifted `W`-phase (Bridgeland, Lemma 7.4). -/
theorem botPhase_topPhase_of_isThinDeformedSemistable
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hss : IsThinDeformedSemistable σ₀ W a b X) (hX : ¬ IsZero X) :
    thinLiftedPhase W cl a b X - ε < σ₀.slicing.botPhase X hX ∧
      σ₀.slicing.topPhase X hX < thinLiftedPhase W cl a b X + ε := by
  let P₀ := σ₀.slicing
  let T := (P₀.exists_harderNarasimhan X).some
  have hm : 0 < T.length := (P₀.tower_length_pos_iff T).mpr hX
  have hTab (i : Fin T.length) : a < T.phase i ∧ T.phase i ≤ b :=
    tower_phase_mem_Ioc_of_sliceIoc P₀ hss.1 T i
  have htop_eq : P₀.topPhase X hX = T.phase ⟨0, hm⟩ := P₀.topPhase_eq_tower_phase hX T
  let lastIdx : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
  have hbot_eq : P₀.botPhase X hX = T.phase lastIdx := P₀.botPhase_eq_tower_phase hX T
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlen1 | hlen2
  · have hsame : P₀.botPhase X hX = P₀.topPhase X hX := by
      rw [hbot_eq, htop_eq]
      refine congr_arg T.phase (Fin.ext ?_)
      dsimp [lastIdx]
      omega
    have hbd := thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW hab0 hab hss.1 hX
    exact ⟨by linarith [hbd.2, hsame], by linarith [hbd.1, hsame]⟩
  · constructor
    · let pre := towerPrefix T (T.length - 1) (Nat.sub_le _ _)
      let Epre := T.obj lastIdx.castSucc
      let B₀ := T.grade lastIdx
      have hsucc : T.obj lastIdx.succ = T.obj (Fin.last T.length) := by
        refine congr_arg T.obj (Fin.ext ?_)
        dsimp [lastIdx]
        omega
      have hΔ_last : Triangle.mk (T.mor₁ lastIdx ≫ eqToHom hsucc ≫ T.isoLast.hom)
          (T.isoLast.inv ≫ eqToHom hsucc.symm ≫ T.mor₂ lastIdx) (T.mor₃ lastIdx) ∈ distTriang D :=
        isomorphic_distinguished _ (T.distinguished lastIdx) _
          (Triangle.isoMk _ _ (Iso.refl _) (T.isoLast.symm ≪≫ eqToIso hsucc.symm) (Iso.refl _)
            (by simp [Category.assoc]) (by simp [Category.assoc]) (by simp))
      have hEpre_mem : P₀.sliceIoc a b Epre :=
        ⟨⟨pre, fun r ↦ (hTab (Fin.castLE (Nat.sub_le _ _) r)).1⟩,
          ⟨pre, fun r ↦ (hTab (Fin.castLE (Nat.sub_le _ _) r)).2⟩⟩
      have hzEpre : ¬ IsZero Epre := (P₀.tower_length_pos_iff pre).mp (by
        dsimp [pre, towerPrefix]
        omega)
      have hB₀_mem : P₀.sliceIoc a b B₀ :=
        ⟨P₀.slice_le_sliceIoi (hTab lastIdx).1 B₀ (T.grade_mem lastIdx),
          P₀.slice_le_sliceIic (hTab lastIdx).2 B₀ (T.grade_mem lastIdx)⟩
      have hzB₀ : ¬ IsZero B₀ := T.not_isZero_grade lastIdx
      have hle := hss.2 _ _ _ hΔ_last hEpre_mem hB₀_mem hzEpre hzB₀
      have hss_tri := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
        hΔ_last hEpre_mem hss.1 hB₀_mem hzEpre hX hzB₀
      have hX_le_B₀ : thinLiftedPhase W cl a b X ≤ thinLiftedPhase W cl a b B₀ :=
        hss_tri.2.2.2.mp (hss_tri.2.2.1.mpr hle)
      have hB₀_bd := thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW hab0 hab hB₀_mem hzB₀
      have hB₀_top : P₀.topPhase B₀ hzB₀ = T.phase lastIdx :=
        P₀.topPhase_eq_of_slice hzB₀ (T.grade_mem lastIdx)
      linarith [hX_le_B₀, hB₀_bd.2, hB₀_top, hbot_eq]
    · obtain ⟨Q₀, f₀, g₀, k₀, TQ₀, hlen₀, hΔ₀, hph₀⟩ :=
        T.exists_split_triangle 1 (Nat.le_of_lt hlen2)
      let A₀ := T.obj ⟨1, Nat.succ_lt_succ hm⟩
      have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
        (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
      let e₀ : A₀ ≅ T.grade ⟨0, hm⟩ := asIso (T.mor₂ ⟨0, hm⟩)
      have hA₀_slice : P₀.slice (T.phase ⟨0, hm⟩) A₀ :=
        (P₀.slice (T.phase ⟨0, hm⟩)).prop_of_iso e₀.symm (T.grade_mem ⟨0, hm⟩)
      have hzA₀ : ¬ IsZero A₀ := fun hZ ↦ T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm)
      have hA₀_mem : P₀.sliceIoc a b A₀ :=
        ⟨P₀.slice_le_sliceIoi (hTab ⟨0, hm⟩).1 A₀ hA₀_slice,
          P₀.slice_le_sliceIic (hTab ⟨0, hm⟩).2 A₀ hA₀_slice⟩
      have hQ₀_mem : P₀.sliceIoc a b Q₀ :=
        ⟨⟨TQ₀, fun r ↦ by
            rw [hph₀ r]
            exact (hTab ⟨1 + r.1, by omega⟩).1⟩,
          ⟨TQ₀, fun r ↦ by
            rw [hph₀ r]
            exact (hTab ⟨1 + r.1, by omega⟩).2⟩⟩
      have hzQ₀ : ¬ IsZero Q₀ := (P₀.tower_length_pos_iff TQ₀).mp (by omega)
      have hle := hss.2 f₀ g₀ k₀ hΔ₀ hA₀_mem hQ₀_mem hzA₀ hzQ₀
      have hss_tri := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
        hΔ₀ hA₀_mem hss.1 hQ₀_mem hzA₀ hX hzQ₀
      have hA₀_le_X : thinLiftedPhase W cl a b A₀ ≤ thinLiftedPhase W cl a b X :=
        hss_tri.2.2.1.mpr hle
      have hA₀_bd := thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW hab0 hab hA₀_mem hzA₀
      have hA₀_bot : P₀.botPhase A₀ hzA₀ = T.phase ⟨0, hm⟩ :=
        P₀.botPhase_eq_of_slice hzA₀ hA₀_slice
      linarith [hA₀_le_X, hA₀_bd.1, hA₀_bot, htop_eq]

/-- Every nonzero `(W, a, b)`-semistable object `X` of lifted phase `ψ` belongs to
`σ₀.slicing.sliceIoc (ψ - ε) (ψ + ε)`. -/
theorem mem_sliceIoc_of_isThinDeformedSemistable
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hss : IsThinDeformedSemistable σ₀ W a b X) (hX : ¬ IsZero X) :
    σ₀.slicing.sliceIoc (thinLiftedPhase W cl a b X - ε)
      (thinLiftedPhase W cl a b X + ε) X := by
  obtain ⟨hbot, htop⟩ :=
    botPhase_topPhase_of_isThinDeformedSemistable σ₀ hε0 hε1 hW hab0 hab hss hX
  let T := (σ₀.slicing.exists_harderNarasimhan X).some
  have hm : 0 < T.length := (σ₀.slicing.tower_length_pos_iff T).mpr hX
  have htop_eq := σ₀.slicing.topPhase_eq_tower_phase hX T
  have hbot_eq := σ₀.slicing.botPhase_eq_tower_phase hX T
  refine ⟨⟨T, fun i ↦ ?_⟩, ⟨T, fun i ↦ ?_⟩⟩
  · have hi : T.phase ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ T.phase i :=
      T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
    linarith [hbot, hbot_eq, hi]
  · have hi : T.phase i ≤ T.phase ⟨0, hm⟩ :=
      T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    linarith [htop, htop_eq, hi]

end ThinFiltration

omit [EssentiallySmall.{w} D] in
private lemma sliceIoi_ext (P : Slicing D) {a : ℝ} {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : P.sliceIoi a T.obj₁) (h3 : P.sliceIoi a T.obj₃) : P.sliceIoi a T.obj₂ := by
  have i1 : (P.tStructure a).IsLE T.obj₁ 0 := ⟨by rwa [P.tStructure_le, Int.cast_zero, sub_zero]⟩
  have i3 : (P.tStructure a).IsLE T.obj₃ 0 := ⟨by rwa [P.tStructure_le, Int.cast_zero, sub_zero]⟩
  have i2 := ((P.tStructure a).isLE₂ T hT 0 i1 i3).le
  rwa [P.tStructure_le, Int.cast_zero, sub_zero] at i2

omit [EssentiallySmall.{w} D] in
private lemma sliceIic_ext (P : Slicing D) {b : ℝ} {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : P.sliceIic b T.obj₁) (h3 : P.sliceIic b T.obj₃) : P.sliceIic b T.obj₂ := by
  have i1 : (P.tStructure b).IsGE T.obj₁ 1 :=
    ⟨by rwa [P.tStructure_ge, Int.cast_one, add_sub_cancel_right]⟩
  have i3 : (P.tStructure b).IsGE T.obj₃ 1 :=
    ⟨by rwa [P.tStructure_ge, Int.cast_one, add_sub_cancel_right]⟩
  have i2 := ((P.tStructure b).isGE₂ T hT 1 i1 i3).ge
  rwa [P.tStructure_ge, Int.cast_one, add_sub_cancel_right] at i2

omit [EssentiallySmall.{w} D] in
private lemma sliceIoc_ext (P : Slicing D) {a b : ℝ} {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : P.sliceIoc a b T.obj₁) (h3 : P.sliceIoc a b T.obj₃) : P.sliceIoc a b T.obj₂ :=
  ⟨sliceIoi_ext P hT h1.1 h3.1, sliceIic_ext P hT h1.2 h3.2⟩

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private lemma sliceIoc_mono (P : Slicing D) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    {X : D} (hX : P.sliceIoc a₁ b₁ X) : P.sliceIoc a₂ b₂ X :=
  ⟨P.sliceIoi_antitone ha X hX.1, P.sliceIic_monotone hb X hX.2⟩

omit [EssentiallySmall.{w} D] in
private lemma exists_heart_cut_shortExact (P : Slicing D) {a θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (E : (P.tStructure a).heart.FullSubcategory) :
    ∃ (ET EF : (P.tStructure a).heart.FullSubcategory)
      (ι : ET ⟶ E) (π : E ⟶ EF) (w : EF.obj ⟶ (ET.obj)⟦(1 : ℤ)⟧)
      (hcomp : ι ≫ π = 0),
      (ShortComplex.mk ι π hcomp).ShortExact ∧
        Triangle.mk ι.hom π.hom w ∈ distTriang D ∧
        P.sliceIoi (a + θ) ET.obj ∧
        P.sliceIic (a + θ) EF.obj := by
  have hE_mem : P.sliceIoc a (a + 1) E.obj := by
    rw [← P.tStructure_heart a]
    exact E.2
  let c := a + θ
  let u := ((P.tStructure c).truncLEι 0).app E.obj
  let v := ((P.tStructure c).truncGTπ 0).app E.obj
  let w := ((P.tStructure c).truncGTδLE 0).app E.obj
  have hΔ : Triangle.mk u v w ∈ distTriang D :=
    (P.tStructure c).triangleLEGT_distinguished 0 E.obj
  let E_T := ((P.tStructure c).truncLE 0).obj E.obj
  let E_F := ((P.tStructure c).truncGT 0).obj E.obj
  have hET_gtc : P.sliceIoi c E_T := by
    have h0 := ((P.tStructure c).isLE_truncLE_obj E.obj 0 0 le_rfl).le
    rwa [P.tStructure_le c 0, Int.cast_zero, sub_zero] at h0
  have hEF_lec : P.sliceIic c E_F := by
    have h1 := ((P.tStructure c).isGE_truncGT_obj E.obj 0 1 le_rfl).ge
    rwa [P.tStructure_ge c 1, Int.cast_one, add_sub_cancel_right] at h1
  have hEF_shift : P.sliceIic (a + 1) (E_F⟦(-1 : ℤ)⟧) := by
    have hs := (P.sliceIic_shift_iff (-1) c E_F).mpr hEF_lec
    refine P.sliceIic_monotone ?_ _ hs
    dsimp [c]
    push_cast
    linarith [hθ.2]
  have hET_le1 : P.sliceIic (a + 1) E_T :=
    sliceIic_ext P (inv_rot_of_distTriang _ hΔ) hEF_shift hE_mem.2
  have hET_shift : P.sliceIoi a (E_T⟦(1 : ℤ)⟧) := by
    have hs := (P.sliceIoi_shift_iff 1 c E_T).mpr hET_gtc
    refine P.sliceIoi_antitone ?_ _ hs
    dsimp [c]
    push_cast
    linarith [hθ.1]
  have hEF_gta : P.sliceIoi a E_F :=
    sliceIoi_ext P (rot_of_distTriang _ hΔ) hE_mem.1 hET_shift
  let ET : (P.tStructure a).heart.FullSubcategory := ⟨E_T, by
    rw [P.tStructure_heart a]
    refine ⟨P.sliceIoi_antitone ?_ _ hET_gtc, hET_le1⟩
    dsimp [c]
    linarith [hθ.1]⟩
  let EF : (P.tStructure a).heart.FullSubcategory := ⟨E_F, by
    rw [P.tStructure_heart a]
    refine ⟨hEF_gta, P.sliceIic_monotone ?_ _ hEF_lec⟩
    dsimp [c]
    linarith [hθ.2]⟩
  let ι : ET ⟶ E := ObjectProperty.homMk u
  let π : E ⟶ EF := ObjectProperty.homMk v
  have hcomp : ι ≫ π = 0 :=
    ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ (Triangle.mk u v w) hΔ)
  have hSES : (ShortComplex.mk ι π hcomp).ShortExact :=
    ((P.tStructure a).heart_shortExact_iff_exists_distTriang _).mpr ⟨w, hΔ⟩
  exact ⟨ET, EF, ι, π, w, hcomp, hSES, hΔ, hET_gtc, hEF_lec⟩

/-- Subobjects in `(P.tStructure a).heart.FullSubcategory` of an object in `P.sliceIoc a (a + θ)`
(`θ ∈ [0, 1]`) also lie in `P.sliceIoc a (a + θ)`. -/
theorem heart_subobject_mem_sliceIoc (P : Slicing D) {a θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {A X : (P.tStructure a).heart.FullSubcategory} (f : A ⟶ X) [Mono f]
    (hX : P.sliceIoc a (a + θ) X.obj) :
    P.sliceIoc a (a + θ) A.obj := by
  have _ : EssentiallySmall.{w} D := inferInstance
  obtain ⟨TA, FA, ι, π, w, _, hSES, hΔ, hTA_gt, hFA_le⟩ := exists_heart_cut_shortExact P hθ A
  have hA_heart : P.sliceIoc a (a + 1) A.obj := by
    rw [← P.tStructure_heart a]
    exact A.2
  have hcomp0 : ι ≫ f = 0 :=
    ObjectProperty.hom_ext _ (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hTA_gt hX.2 (ι ≫ f).hom)
  have hι0 : ι = 0 := (cancel_mono f).mp (by rw [hcomp0, zero_comp])
  have : Mono ι := hSES.mono_f
  have hTA_zero : IsZero TA :=
    (IsZero.iff_id_eq_zero TA).mpr
      ((cancel_mono ι).mp (by rw [hι0, comp_zero, zero_comp]))
  have hTA_obj_zero : IsZero TA.obj := (P.tStructure a).heart.ι.map_isZero hTA_zero
  have hIsoπ : IsIso π.hom := (Triangle.isZero₁_iff_isIso₂ _ hΔ).mp hTA_obj_zero
  exact ⟨hA_heart.1, (P.sliceIic (a + θ)).prop_of_iso (asIso π.hom).symm hFA_le⟩

/-- Quotients in `(P.tStructure a).heart.FullSubcategory` of an object in `P.sliceIoi (a + θ)`
(`θ ∈ [0, 1]`) also lie in `P.sliceIoi (a + θ)`. -/
theorem heart_quotient_mem_sliceIoi (P : Slicing D) {a θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {X Q : (P.tStructure a).heart.FullSubcategory} (g : X ⟶ Q) [Epi g]
    (hX : P.sliceIoi (a + θ) X.obj) :
    P.sliceIoi (a + θ) Q.obj := by
  have _ : EssentiallySmall.{w} D := inferInstance
  obtain ⟨TQ, FQ, ι, π, w, _, hSES, hΔ, hTQ_gt, hFQ_le⟩ := exists_heart_cut_shortExact P hθ Q
  have hcomp0 : g ≫ π = 0 :=
    ObjectProperty.hom_ext _ (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hX hFQ_le (g ≫ π).hom)
  have hπ0 : π = 0 := (cancel_epi g).mp (by rw [hcomp0, comp_zero])
  have : Epi π := hSES.epi_g
  have hFQ_zero : IsZero FQ :=
    (IsZero.iff_id_eq_zero FQ).mpr
      ((cancel_epi π).mp (by rw [hπ0, zero_comp, comp_zero]))
  have hFQ_obj_zero : IsZero FQ.obj := (P.tStructure a).heart.ι.map_isZero hFQ_zero
  have hIsoι : IsIso ι.hom := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hFQ_obj_zero
  exact (P.sliceIoi (a + θ)).prop_of_iso (asIso ι.hom) hTQ_gt

section ThinTowerHelpers

private noncomputable def towerOfIsZero (slice : ℝ → ObjectProperty D) {E : D} (hE : IsZero E) :
    HarderNarasimhanTower slice E where
  length := 0
  obj _ := 0
  grade := Fin.elim0
  phase := Fin.elim0
  isZero_zero := isZero_zero D
  isoLast := (isZero_zero D).iso hE
  phase_strictAnti i := Fin.elim0 i
  grade_mem i := Fin.elim0 i
  not_isZero_grade i := Fin.elim0 i
  mor₁ i := Fin.elim0 i
  mor₂ i := Fin.elim0 i
  mor₃ i := Fin.elim0 i
  distinguished i := Fin.elim0 i

private noncomputable def towerSingle {slice : ℝ → ObjectProperty D} {E : D} {φ : ℝ}
    (hφ : slice φ E) (hE : ¬ IsZero E) : HarderNarasimhanTower slice E where
  length := 1
  obj i := if i.1 = 0 then 0 else E
  grade _ := E
  phase _ := φ
  isZero_zero := isZero_zero D
  isoLast := Iso.refl E
  phase_strictAnti _ _ hij := by omega
  grade_mem _ := hφ
  not_isZero_grade _ := hE
  mor₁ _ := 0
  mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E
  mor₃ _ := 0
  distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E

private noncomputable def towerSnoc {slice : ℝ → ObjectProperty D} {E E' A : D}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ} (hψ : ∀ i : Fin T.length, ψ < T.phase i)
    (hA : slice ψ A) (hA0 : ¬ IsZero A) {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) : HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : D :=
    if hi : i.1 ≤ T.length then T.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : D := if hi : i.1 < T.length then T.grade ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.castSucc = T.obj (⟨i.1, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.succ = T.obj (⟨i.1, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) := by
    refine (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congr_arg T.obj (Fin.ext ?_))
    dsimp
    omega
  have hs_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : objFn i.succ = E' := by
    refine dite_eq_right ?_
    dsimp
    omega
  have hg_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) : gradeFn i = T.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : gradeFn i = A := dite_eq_right hi
  { length := T.length + 1
    obj := objFn
    grade := gradeFn
    phase := fun i ↦ if hi : i.1 < T.length then T.phase ⟨i.1, hi⟩ else ψ
    isZero_zero := by simpa [objFn] using T.isZero_zero
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length)))
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.1 < T.length
      · have hi := Nat.lt_trans hij hj
        simpa [hi, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · have hi := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)
        simpa [hi, hj] using hψ ⟨i.1, hi⟩
    grade_mem := fun i ↦ by
      dsimp [gradeFn]
      split_ifs with hi
      · exact T.grade_mem ⟨i.1, hi⟩
      · exact hA
    not_isZero_grade := fun i ↦ by
      dsimp [gradeFn]
      split_ifs with hi
      · exact T.not_isZero_grade ⟨i.1, hi⟩
      · exact hA0
    mor₁ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hc_lt hi) ≫ T.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm
    mor₂ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hs_lt hi) ≫ T.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm
    mor₃ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hg_lt hi) ≫ T.mor₃ ⟨i.1, hi⟩ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫ (T.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧'
    distinguished := fun i ↦ by
      by_cases hi : i.1 < T.length
      · simp only [hi, ↓reduceDIte]
        refine isomorphic_distinguished _ (T.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi)) (eqToIso (hg_lt hi))
            (by simp) (by simp) ?_)
        dsimp
        rw [Category.assoc, Category.assoc, ← Functor.map_comp]
        simp
      · simp only [hi, ↓reduceDIte]
        refine isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ T.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp) ?_)
        dsimp
        rw [Category.assoc, Category.assoc, ← Functor.map_comp]
        simp }

omit [EssentiallySmall.{w} D] in
private lemma exists_concat_thin_tower {slice : ℝ → ObjectProperty D}
    [∀ φ, (slice φ).IsClosedUnderIsomorphisms] :
    ∀ (m : ℕ) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → (TX : HarderNarasimhanTower slice X) →
      (TZ : HarderNarasimhanTower slice Z) → TZ.length = m →
      (∀ (j : Fin TZ.length) (i : Fin TX.length), TZ.phase j < TX.phase i) →
      ∃ TY : HarderNarasimhanTower slice Y, ∀ r : Fin TY.length,
        (∃ i : Fin TX.length, TY.phase r = TX.phase i) ∨
        (∃ j : Fin TZ.length, TY.phase r = TZ.phase j) := by
  intro m
  induction m with
  | zero =>
    intro X Y Z u v w hΔ TX TZ hlen _
    have hZ0 : IsZero Z :=
      ((Fin.ext hlen : Fin.last TZ.length = 0) ▸ TZ.isZero_zero).of_iso TZ.isoLast.symm
    have hIso : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hZ0
    exact ⟨{ TX with isoLast := TX.isoLast ≪≫ asIso u }, fun r ↦ Or.inl ⟨r, rfl⟩⟩
  | succ m ih =>
    intro X Y Z u v w hΔ TX TZ hlen hsep
    have hm : 0 < TZ.length := by omega
    have hIso₀ : IsIso (TZ.mor₂ ⟨0, hm⟩) :=
      (Triangle.isZero₁_iff_isIso₂ _ (TZ.distinguished ⟨0, hm⟩)).mp TZ.isZero_zero
    let e₀ : TZ.obj ⟨1, Nat.succ_lt_succ hm⟩ ≅ TZ.grade ⟨0, hm⟩ := asIso (TZ.mor₂ ⟨0, hm⟩)
    obtain ⟨Q, fQ, gQ, hQ, TQ, hlenQ, hΔQ, hphQ⟩ := TZ.exists_split_triangle 1 hm
    obtain ⟨M, fM, kM, hTM⟩ := distinguished_cocone_triangle₁ (v ≫ gQ)
    let o := Triangulated.someOctahedron' rfl hΔ hΔQ hTM
    let TM := towerSnoc TX (fun i ↦ hsep ⟨0, hm⟩ i)
      ((slice (TZ.phase ⟨0, hm⟩)).prop_of_iso e₀.symm (TZ.grade_mem ⟨0, hm⟩))
      (fun hZ ↦ TZ.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm)) o.mem
    have hTM_lt {r : Fin TM.length} (hr : r.1 < TX.length) : TM.phase r = TX.phase ⟨r.1, hr⟩ :=
      dite_eq_left hr
    have hTM_ge {r : Fin TM.length} (hr : ¬ r.1 < TX.length) : TM.phase r = TZ.phase ⟨0, hm⟩ :=
      dite_eq_right hr
    have hsepQ : ∀ (j : Fin TQ.length) (r : Fin TM.length), TQ.phase j < TM.phase r := by
      intro j r
      rw [hphQ j]
      by_cases hr : r.1 < TX.length
      · rw [hTM_lt hr]
        exact hsep ⟨1 + j.1, by omega⟩ ⟨r.1, hr⟩
      · rw [hTM_ge hr]
        exact TZ.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨TY, hTY⟩ := ih hTM TM TQ (by omega) hsepQ
    refine ⟨TY, fun r ↦ (hTY r).elim (fun ⟨rM, hrM⟩ ↦ ?_)
      fun ⟨jQ, hjQ⟩ ↦ Or.inr ⟨⟨1 + jQ.1, by omega⟩, hjQ.trans (hphQ jQ)⟩⟩
    by_cases hr : rM.1 < TX.length
    · exact Or.inl ⟨⟨rM.1, hr⟩, hrM.trans (hTM_lt hr)⟩
    · exact Or.inr ⟨⟨0, hm⟩, hrM.trans (hTM_ge hr)⟩

omit [IsTriangulated D] in
private lemma thinTower_grade_props {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) (W : V →L[ℝ] ℂ) (a b : ℝ) {E : D}
    (T : HarderNarasimhanTower (thinDeformedSlice σ₀ W a b) E) (j : Fin T.length) :
    IsThinDeformedSemistable σ₀ W a b (T.grade j) ∧
      thinLiftedPhase W cl a b (T.grade j) = T.phase j := by
  rcases T.grade_mem j with h0 | ⟨_, hss, hph⟩
  · exact (T.not_isZero_grade j h0).elim
  · exact ⟨hss, hph⟩

omit [EssentiallySmall.{w} D] in
private lemma thinTower_obj_mem_sliceIoc_of_grades {P : Slicing D} {slice : ℝ → ObjectProperty D}
    {a' b' : ℝ} {E : D} (T : HarderNarasimhanTower slice E)
    (hgr : ∀ j : Fin T.length, P.sliceIoc a' b' (T.grade j)) :
    (∀ i : Fin (T.length + 1), P.sliceIoc a' b' (T.obj i)) ∧ P.sliceIoc a' b' E := by
  have hstep : ∀ (k : ℕ) (hk : k < T.length + 1), P.sliceIoc a' b' (T.obj ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (P.sliceIoc a' b').prop_of_isZero T.isZero_zero
    | succ k ih =>
      intro hk
      have hk' : k < T.length := Nat.lt_of_succ_lt_succ hk
      exact sliceIoc_ext P (T.distinguished ⟨k, hk'⟩) (ih (Nat.lt_succ_of_lt hk')) (hgr ⟨k, hk'⟩)
  exact ⟨fun i ↦ hstep i.1 i.2, (P.sliceIoc a' b').prop_of_iso T.isoLast (hstep T.length _)⟩

private noncomputable abbrev thinPosRe {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) (a b : ℝ) (Y : D) : ℝ :=
  (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of Y))).re

omit [IsTriangulated D] in
private lemma thinPosRe_eq_zero_of_isZero {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) (a b : ℝ) {Y : D} (hY : IsZero Y) :
    thinPosRe σ₀ a b Y = 0 := by
  dsimp [thinPosRe]
  rw [TauCeti.TriangulatedK0.of_eq_zero_of_isZero hY, map_zero, map_zero, mul_zero,
    Complex.zero_re]

omit [IsTriangulated D] in
private lemma thinPosRe_distTriang {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) (a b : ℝ)
    {X₁ X₂ X₃ : D} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) :
    thinPosRe σ₀ a b X₂ = thinPosRe σ₀ a b X₁ + thinPosRe σ₀ a b X₃ := by
  have hK : TauCeti.TriangulatedK0.of X₂ =
      TauCeti.TriangulatedK0.of X₁ + TauCeti.TriangulatedK0.of X₃ :=
    TauCeti.TriangulatedK0.of_distTriang hT
  dsimp [thinPosRe]
  rw [hK, map_add, map_add, mul_add, Complex.add_re]

private lemma thinTower_not_isZero_and_phase_le_top {V : Type uV} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8) {E : D}
    (T : HarderNarasimhanTower (thinDeformedSlice σ₀ W a b) E) (hm : 0 < T.length) :
    ¬ IsZero E ∧ thinLiftedPhase W cl a b E ≤ T.phase ⟨0, hm⟩ := by
  have hobj_mem := (thinTower_obj_mem_sliceIoc_of_grades T
    (fun j ↦ (thinTower_grade_props σ₀ W a b T j).1.1)).1
  have hstep : ∀ (k : ℕ) (hk : k ≤ T.length), 1 ≤ k →
      ¬ IsZero (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) ∧
        thinLiftedPhase W cl a b (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) ≤ T.phase ⟨0, hm⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ hk1
      omega
    | succ k ih =>
      intro hk _
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
          (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
        let e₀ : T.obj ⟨1, Nat.succ_lt_succ hm⟩ ≅ T.grade ⟨0, hm⟩ := asIso (T.mor₂ ⟨0, hm⟩)
        refine ⟨fun hZ ↦ T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm), ?_⟩
        rw [thinLiftedPhase_congr_iso W cl a b e₀, (thinTower_grade_props σ₀ W a b T ⟨0, hm⟩).2]
      · obtain ⟨hz_k, hph_k⟩ := ih (Nat.le_of_succ_le hk) hk_pos
        let idx : Fin T.length := ⟨k, hk⟩
        have hgr_props := thinTower_grade_props σ₀ W a b T idx
        have hre_k := (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab
          (hobj_mem idx.castSucc) hz_k).1
        have hre_gr := (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab
          hgr_props.1.1 (T.not_isZero_grade idx)).1
        have hre_succ : 0 < thinPosRe σ₀ a b (T.obj idx.succ) := by
          rw [thinPosRe_distTriang σ₀ a b (T.distinguished idx)]
          exact add_pos hre_k hre_gr
        have hz_succ : ¬ IsZero (T.obj idx.succ) := fun hZ ↦ by
          linarith [thinPosRe_eq_zero_of_isZero σ₀ a b hZ]
        refine ⟨hz_succ, ?_⟩
        have hss_tri := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
          (T.distinguished idx) (hobj_mem idx.castSucc) (hobj_mem idx.succ) hgr_props.1.1
          hz_k hz_succ (T.not_isZero_grade idx)
        have hidx_lt : T.phase idx < T.phase ⟨0, hm⟩ :=
          T.phase_strictAnti (Fin.mk_lt_mk.mpr hk_pos)
        rcases lt_or_ge (thinLiftedPhase W cl a b (T.grade idx))
            (thinLiftedPhase W cl a b (T.obj idx.castSucc)) with hlt | hge
        · exact le_of_lt ((hss_tri.1.mpr hlt).trans_le hph_k)
        · have hle_succ :
              thinLiftedPhase W cl a b (T.obj idx.succ) ≤ thinLiftedPhase W cl a b (T.grade idx) :=
            hss_tri.2.2.2.mp (hss_tri.2.2.1.mpr hge)
          have hsucc_eq : T.obj ⟨k + 1, Nat.lt_succ_of_le hk⟩ = T.obj idx.succ := rfl
          rw [hsucc_eq]
          linarith [hle_succ, hgr_props.2, hidx_lt]
  obtain ⟨hz_last, hph_last⟩ := hstep T.length le_rfl hm
  exact ⟨fun hZ ↦ hz_last (hZ.of_iso T.isoLast),
    (thinLiftedPhase_congr_iso W cl a b T.isoLast).symm.trans_le hph_last⟩

end ThinTowerHelpers

/-- Existence of deformed Harder–Narasimhan triangle towers on a thin slice `(a, b]` of width
`0 < b - a ≤ 7 / 8` via finite lattice maximization (Bridgeland, Lemma 7.3). -/
theorem exists_thin_harderNarasimhan {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hX_mem : σ₀.slicing.sliceIoc a b X) :
    ∃ T : HarderNarasimhanTower (thinDeformedSlice σ₀ W a b) X,
      (∀ i : Fin (T.length + 1), σ₀.slicing.sliceIoc a b (T.obj i)) ∧
        ∀ j : Fin T.length, T.phase j ∈ Set.Ioo (a - ε) (b + ε) := by
  suffices hEx : Nonempty (HarderNarasimhanTower (thinDeformedSlice σ₀ W a b) X) by
    obtain ⟨T⟩ := hEx
    refine ⟨T, (thinTower_obj_mem_sliceIoc_of_grades T
      (fun j ↦ (thinTower_grade_props σ₀ W a b T j).1.1)).1, fun j ↦ ?_⟩
    obtain ⟨hss_j, hph_j⟩ := thinTower_grade_props σ₀ W a b T j
    have hz_j := T.not_isZero_grade j
    have hbd := thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW hab0 hab hss_j.1 hz_j
    let TG := (σ₀.slicing.exists_harderNarasimhan (T.grade j)).some
    have hmG : 0 < TG.length := (σ₀.slicing.tower_length_pos_iff TG).mpr hz_j
    have hbot_eq := σ₀.slicing.botPhase_eq_tower_phase hz_j TG
    have htop_eq := σ₀.slicing.topPhase_eq_tower_phase hz_j TG
    have ha_lt := (tower_phase_mem_Ioc_of_sliceIoc σ₀.slicing hss_j.1 TG
      ⟨TG.length - 1, Nat.sub_lt hmG zero_lt_one⟩).1
    have hb_le := (tower_phase_mem_Ioc_of_sliceIoc σ₀.slicing hss_j.1 TG ⟨0, hmG⟩).2
    exact ⟨by linarith [hbd.1, hph_j, hbot_eq, ha_lt],
      by linarith [hbd.2, hph_j, htop_eq, hb_le]⟩
  by_cases hX0 : IsZero X
  · exact ⟨towerOfIsZero (thinDeformedSlice σ₀ W a b) hX0⟩
  · classical
    let posReVec (γ : V) : ℝ := (thinCenterRot a b * σ₀.linearCharge γ).re
    let vecPhase (γ : V) : ℝ := (a + b) / 2 + (thinCenterRot a b * W γ).arg / Real.pi
    let M₀ : ℝ := thinPosRe σ₀ a b X
    let C₀ : ℝ := thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)
    obtain ⟨hM₀_pos, hX_norm⟩ :=
      re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hX_mem hX0
    have hC₀_nonneg : 0 ≤ C₀ := by
      by_contra hlt
      have hneg : C₀ * M₀ < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hlt) hM₀_pos
      dsimp [C₀, M₀] at hneg
      linarith [norm_nonneg (cl (TauCeti.TriangulatedK0.of X)), hX_norm]
    let S_lat : Set V := {γ : V | (γ ∈ (Γ : Set V) ∧ ‖γ‖ ≤ C₀ * M₀) ∧ 0 < posReVec γ}
    have hFin : S_lat.Finite := (finite_thinActiveLattice Γ (C₀ * M₀)).subset fun _ h ↦ h.1
    let F : Finset V := hFin.toFinset
    have hmem_F_of_obj {Y : D} (hY_mem : σ₀.slicing.sliceIoc a b Y) (hzY : ¬ IsZero Y)
        (hY_le : thinPosRe σ₀ a b Y ≤ M₀) : cl (TauCeti.TriangulatedK0.of Y) ∈ F := by
      obtain ⟨hY_pos, hY_norm⟩ :=
        re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hY_mem hzY
      exact hFin.mem_toFinset.mpr ⟨⟨hv _, hY_norm.trans
        (mul_le_mul_of_nonneg_left hY_le hC₀_nonneg)⟩, hY_pos⟩
    have hF_ne : F.Nonempty := ⟨cl (TauCeti.TriangulatedK0.of X), hmem_F_of_obj hX_mem hX0 le_rfl⟩
    obtain ⟨γ_min, hγ_min_mem, hγ_min_le⟩ := Finset.exists_min_image F posReVec hF_ne
    let δ_min : ℝ := posReVec γ_min
    have hδ_pos : 0 < δ_min := (hFin.mem_toFinset.mp hγ_min_mem).2
    have hδ_le_obj {Y : D} (hY_mem : σ₀.slicing.sliceIoc a b Y) (hzY : ¬ IsZero Y)
        (hY_le : thinPosRe σ₀ a b Y ≤ M₀) : δ_min ≤ thinPosRe σ₀ a b Y :=
      hγ_min_le (cl (TauCeti.TriangulatedK0.of Y)) (hmem_F_of_obj hY_mem hzY hY_le)
    have hmain : ∀ (n : ℕ) {Y : D}, σ₀.slicing.sliceIoc a b Y → thinPosRe σ₀ a b Y ≤ M₀ →
        thinPosRe σ₀ a b Y < (n : ℝ) * δ_min →
        Nonempty (HarderNarasimhanTower (thinDeformedSlice σ₀ W a b) Y) := by
      intro n
      induction n with
      | zero =>
        intro Y hY_mem _ hY_lt
        by_cases hY0 : IsZero Y
        · exact ⟨towerOfIsZero (thinDeformedSlice σ₀ W a b) hY0⟩
        · have hY_pos :=
            (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hY_mem hY0).1
          rw [Nat.cast_zero, zero_mul] at hY_lt
          exact (lt_irrefl (0 : ℝ) (hY_pos.trans hY_lt)).elim
      | succ n ih =>
        intro Y hY_mem hY_leM hY_lt
        by_cases hY0 : IsZero Y
        · exact ⟨towerOfIsZero (thinDeformedSlice σ₀ W a b) hY0⟩
        · by_cases hY_ss : IsThinDeformedSemistable σ₀ W a b Y
          · exact ⟨towerSingle (Or.inr ⟨hY0, hY_ss, rfl⟩) hY0⟩
          · let IsDestab (γ : V) : Prop :=
              ∃ (A Q : D) (f : A ⟶ Y) (g : Y ⟶ Q) (h : Q ⟶ A⟦(1 : ℤ)⟧),
                Triangle.mk f g h ∈ distTriang D ∧
                σ₀.slicing.sliceIoc a b A ∧ σ₀.slicing.sliceIoc a b Q ∧
                ¬ IsZero A ∧ ¬ IsZero Q ∧
                thinLiftedPhase W cl a b Y < thinLiftedPhase W cl a b A ∧
                cl (TauCeti.TriangulatedK0.of A) = γ
            have hDestab_mem_F {A Q : D} {f : A ⟶ Y} {g : Y ⟶ Q} {h : Q ⟶ A⟦(1 : ℤ)⟧}
                (hΔ : Triangle.mk f g h ∈ distTriang D)
                (hA : σ₀.slicing.sliceIoc a b A) (hQ : σ₀.slicing.sliceIoc a b Q)
                (hzA : ¬ IsZero A) (hzQ : ¬ IsZero Q) :
                cl (TauCeti.TriangulatedK0.of A) ∈ F ∧
                  thinPosRe σ₀ a b Q ≤ thinPosRe σ₀ a b Y - δ_min := by
              have hsum := thinPosRe_distTriang σ₀ a b hΔ
              have hQ_pos :=
                (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hQ hzQ).1
              have hA_leM : thinPosRe σ₀ a b A ≤ M₀ := by linarith [hsum, hQ_pos, hY_leM]
              have hA_δ := hδ_le_obj hA hzA hA_leM
              exact ⟨hmem_F_of_obj hA hzA hA_leM, by linarith [hsum, hA_δ]⟩
            let FY : Finset V := F.filter IsDestab
            have hFY_ne : FY.Nonempty := by
              have hnot_all : ¬ ∀ ⦃A B : D⦄ (f : A ⟶ Y) (g : Y ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
                  Triangle.mk f g h ∈ distTriang D →
                  σ₀.slicing.sliceIoc a b A → σ₀.slicing.sliceIoc a b B →
                  ¬ IsZero A → ¬ IsZero B →
                  thinLiftedPhase W cl a b A ≤ thinLiftedPhase W cl a b B :=
                fun hall ↦ hY_ss ⟨hY_mem, hall⟩
              push Not at hnot_all
              obtain ⟨A₀, Q₀, f₀, g₀, h₀, hΔ₀, hA₀, hQ₀, hzA₀, hzQ₀, hlt₀⟩ := hnot_all
              have hss₀ := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
                hΔ₀ hA₀ hY_mem hQ₀ hzA₀ hY0 hzQ₀
              have hAF := (hDestab_mem_F hΔ₀ hA₀ hQ₀ hzA₀ hzQ₀).1
              exact ⟨cl (TauCeti.TriangulatedK0.of A₀), Finset.mem_filter.mpr
                ⟨hAF, A₀, Q₀, f₀, g₀, h₀, hΔ₀, hA₀, hQ₀, hzA₀, hzQ₀, hss₀.1.mpr hlt₀, rfl⟩⟩
            obtain ⟨γ₀, hγ₀_mem, hγ₀_max⟩ := Finset.exists_max_image FY vecPhase hFY_ne
            let FY' : Finset V := FY.filter (fun γ ↦ vecPhase γ = vecPhase γ₀)
            have hFY'_ne : FY'.Nonempty := ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀_mem, rfl⟩⟩
            obtain ⟨γ₁, hγ₁_mem, hγ₁_max⟩ := Finset.exists_max_image FY' posReVec hFY'_ne
            obtain ⟨hγ₁_FY, hγ₁_ph⟩ := Finset.mem_filter.mp hγ₁_mem
            obtain ⟨_, A₁, Q₁, f₁, g₁, h₁, hΔ₁, hA₁, hQ₁, hzA₁, hzQ₁, hlt₁, hcl₁⟩ :=
              Finset.mem_filter.mp hγ₁_FY
            have hmax_cand {A Q : D} {f : A ⟶ Y} {g : Y ⟶ Q} {h : Q ⟶ A⟦(1 : ℤ)⟧}
                (hΔ : Triangle.mk f g h ∈ distTriang D)
                (hA : σ₀.slicing.sliceIoc a b A) (hQ : σ₀.slicing.sliceIoc a b Q)
                (hzA : ¬ IsZero A) (hzQ : ¬ IsZero Q)
                (hlt : thinLiftedPhase W cl a b Y < thinLiftedPhase W cl a b A) :
                thinLiftedPhase W cl a b A ≤ thinLiftedPhase W cl a b A₁ ∧
                  (thinLiftedPhase W cl a b A₁ ≤ thinLiftedPhase W cl a b A →
                    thinPosRe σ₀ a b A ≤ thinPosRe σ₀ a b A₁) := by
              have hAF := (hDestab_mem_F hΔ hA hQ hzA hzQ).1
              have hmem_FY : cl (TauCeti.TriangulatedK0.of A) ∈ FY :=
                Finset.mem_filter.mpr ⟨hAF, A, Q, f, g, h, hΔ, hA, hQ, hzA, hzQ, hlt, rfl⟩
              have hph_le : vecPhase (cl (TauCeti.TriangulatedK0.of A)) ≤ vecPhase γ₁ := by
                rw [hγ₁_ph]
                exact hγ₀_max _ hmem_FY
              have hph_eq_A₁ : vecPhase γ₁ = thinLiftedPhase W cl a b A₁ := by
                rw [← hcl₁]
                rfl
              have hle₁ : thinLiftedPhase W cl a b A ≤ thinLiftedPhase W cl a b A₁ := by
                rw [← hph_eq_A₁]
                exact hph_le
              refine ⟨hle₁, fun hge ↦ ?_⟩
              have heq : vecPhase (cl (TauCeti.TriangulatedK0.of A)) = vecPhase γ₀ := by
                rw [← hγ₁_ph, hph_eq_A₁]
                exact le_antisymm hle₁ hge
              have hre_le := hγ₁_max _ (Finset.mem_filter.mpr ⟨hmem_FY, heq⟩)
              simpa [posReVec, thinPosRe, hcl₁] using hre_le
            have hA₁_ss : IsThinDeformedSemistable σ₀ W a b A₁ := by
              refine ⟨hA₁, fun A' A'' u v w hΔA hA' hA'' hzA' hzA'' ↦ ?_⟩
              by_contra hgt
              push Not at hgt
              have hssA := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
                hΔA hA' hA₁ hA'' hzA' hzA₁ hzA''
              have hltA' : thinLiftedPhase W cl a b A₁ < thinLiftedPhase W cl a b A' :=
                hssA.1.mpr hgt
              obtain ⟨Q', g', h', hΔ'⟩ := distinguished_cocone_triangle (u ≫ f₁)
              let H := Triangulated.someOctahedron rfl hΔA hΔ₁ hΔ'
              have hQ'_mem : σ₀.slicing.sliceIoc a b Q' :=
                sliceIoc_ext σ₀.slicing H.mem hA'' hQ₁
              have hre_A'' :=
                (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hA'' hzA'').1
              have hre_Q₁ :=
                (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hQ₁ hzQ₁).1
              have hre_Q' : 0 < thinPosRe σ₀ a b Q' := by
                rw [thinPosRe_distTriang σ₀ a b H.mem]
                exact add_pos hre_A'' hre_Q₁
              have hzQ' : ¬ IsZero Q' := fun hZ ↦ by
                linarith [thinPosRe_eq_zero_of_isZero σ₀ a b hZ]
              have hle_max := (hmax_cand hΔ' hA' hQ'_mem hzA' hzQ' (hlt₁.trans hltA')).1
              linarith [hltA', hle_max]
            have hQ₁_step := (hDestab_mem_F hΔ₁ hA₁ hQ₁ hzA₁ hzQ₁).2
            have hQ₁_leM : thinPosRe σ₀ a b Q₁ ≤ M₀ := by linarith [hQ₁_step, hδ_pos, hY_leM]
            have hQ₁_lt : thinPosRe σ₀ a b Q₁ < (n : ℝ) * δ_min := by
              push_cast at hY_lt
              linarith [hQ₁_step, hY_lt]
            obtain ⟨TQ₁⟩ := ih hQ₁ hQ₁_leM hQ₁_lt
            let TA₁ : HarderNarasimhanTower (thinDeformedSlice σ₀ W a b) A₁ :=
              towerSingle (Or.inr ⟨hzA₁, hA₁_ss, rfl⟩) hzA₁
            have hsep : ∀ (j : Fin TQ₁.length) (i : Fin TA₁.length),
                TQ₁.phase j < TA₁.phase i := by
              intro j _
              have hmQ : 0 < TQ₁.length := Nat.zero_lt_of_lt j.2
              have hj_le_0 : TQ₁.phase j ≤ TQ₁.phase ⟨0, hmQ⟩ :=
                TQ₁.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
              suffices h0_lt : TQ₁.phase ⟨0, hmQ⟩ < thinLiftedPhase W cl a b A₁ by
                exact hj_le_0.trans_lt h0_lt
              by_contra hge
              push Not at hge
              have hIso₀ : IsIso (TQ₁.mor₂ ⟨0, hmQ⟩) :=
                (Triangle.isZero₁_iff_isIso₂ _ (TQ₁.distinguished ⟨0, hmQ⟩)).mp TQ₁.isZero_zero
              let B₁ := TQ₁.obj ⟨1, Nat.succ_lt_succ hmQ⟩
              let e₀ : B₁ ≅ TQ₁.grade ⟨0, hmQ⟩ := asIso (TQ₁.mor₂ ⟨0, hmQ⟩)
              obtain ⟨hB₁_gr_ss, hB₁_gr_ph⟩ := thinTower_grade_props σ₀ W a b TQ₁ ⟨0, hmQ⟩
              have hB₁_mem : σ₀.slicing.sliceIoc a b B₁ :=
                (σ₀.slicing.sliceIoc a b).prop_of_iso e₀.symm hB₁_gr_ss.1
              have hzB₁ : ¬ IsZero B₁ := fun hZ ↦
                TQ₁.not_isZero_grade ⟨0, hmQ⟩ (hZ.of_iso e₀.symm)
              have hB₁_ph : thinLiftedPhase W cl a b B₁ = TQ₁.phase ⟨0, hmQ⟩ :=
                (thinLiftedPhase_congr_iso W cl a b e₀).trans hB₁_gr_ph
              obtain ⟨Q₂, fQ, gQ, hQ, TQ₂, _, hΔQ, _⟩ := TQ₁.exists_split_triangle 1 hmQ
              by_cases hzQ₂ : IsZero Q₂
              · have hIso_fQ : IsIso fQ := (Triangle.isZero₃_iff_isIso₁ _ hΔQ).mp hzQ₂
                have hph_Q₁ : thinLiftedPhase W cl a b B₁ = thinLiftedPhase W cl a b Q₁ :=
                  thinLiftedPhase_congr_iso W cl a b (asIso fQ)
                have hss₁ := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
                  hΔ₁ hA₁ hY_mem hQ₁ hzA₁ hY0 hzQ₁
                have hQ₁_lt_Y : thinLiftedPhase W cl a b Q₁ < thinLiftedPhase W cl a b Y :=
                  hss₁.2.1.mp hlt₁
                linarith [hlt₁, hge, hB₁_ph, hph_Q₁, hQ₁_lt_Y]
              · obtain ⟨E, fE, kE, hTE⟩ := distinguished_cocone_triangle₁ (g₁ ≫ gQ)
                let o := Triangulated.someOctahedron' rfl hΔ₁ hΔQ hTE
                have hE_mem : σ₀.slicing.sliceIoc a b E :=
                  sliceIoc_ext σ₀.slicing o.mem hA₁ hB₁_mem
                have hre_A₁ :=
                  (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hA₁ hzA₁).1
                have hre_B₁ :=
                  (re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hB₁_mem hzB₁).1
                have hre_E_eq := thinPosRe_distTriang σ₀ a b o.mem
                have hzE : ¬ IsZero E := fun hZ ↦ by
                  linarith [thinPosRe_eq_zero_of_isZero σ₀ a b hZ, hre_E_eq, hre_A₁, hre_B₁]
                have hQ₂_mem : σ₀.slicing.sliceIoc a b Q₂ :=
                  (thinTower_obj_mem_sliceIoc_of_grades TQ₂
                    (fun r ↦ (thinTower_grade_props σ₀ W a b TQ₂ r).1.1)).2
                have hsso := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 hε1 hW hab0 hab
                  o.mem hA₁ hE_mem hB₁_mem hzA₁ hzE hzB₁
                have hA₁_le_B₁ : thinLiftedPhase W cl a b A₁ ≤ thinLiftedPhase W cl a b B₁ := by
                  linarith [hge, hB₁_ph]
                have hA₁_le_E : thinLiftedPhase W cl a b A₁ ≤ thinLiftedPhase W cl a b E :=
                  hsso.2.2.1.mpr hA₁_le_B₁
                have hre_le :=
                  (hmax_cand hTE hE_mem hQ₂_mem hzE hzQ₂ (hlt₁.trans_le hA₁_le_E)).2 hA₁_le_E
                linarith [hre_le, hre_E_eq, hre_B₁]
            obtain ⟨TY, _⟩ := exists_concat_thin_tower TQ₁.length hΔ₁ TA₁ TQ₁ rfl hsep
            exact ⟨TY⟩
    let n₀ : ℕ := Nat.floor (M₀ / δ_min) + 1
    have hX_lt : M₀ < (n₀ : ℝ) * δ_min := by
      have hfl : M₀ / δ_min < (n₀ : ℝ) := by
        dsimp [n₀]
        push_cast
        exact Nat.lt_floor_add_one (M₀ / δ_min)
      exact (div_lt_iff₀ hδ_pos).mp hfl
    exact hmain n₀ hX_mem le_rfl hX_lt

/-- Window independence of deformed semistable slices: whenever `b - a ≤ 7 / 8`, `a ≤ φ - 1 / 4`,
and `φ + 1 / 4 ≤ b`, `thinDeformedSlice σ₀ W a b φ` coincides with `deformedSliceObjProp σ₀ W φ`
(Bridgeland, Lemma 7.5). -/
theorem thinDeformedSlice_iff_deformedSliceObjProp {V : Type uV} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {cl : TauCeti.TriangulatedK0 D →+ V}
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b φ : ℝ} (hab : b - a ≤ 7 / 8) (ha : a ≤ φ - 1 / 4) (hb : φ + 1 / 4 ≤ b) (X : D) :
    thinDeformedSlice σ₀ W a b φ X ↔ deformedSliceObjProp σ₀ W φ X := by
  let P₀ := σ₀.slicing
  let a' := φ - 1 / 4
  let b' := φ + 1 / 4
  have hab0 : 0 < b - a := by linarith
  have hb'a'0 : 0 < b' - a' := by
    dsimp [a', b']
    linarith
  have hb'a' : b' - a' ≤ 7 / 8 := by
    dsimp [a', b']
    linarith
  by_cases hX0 : IsZero X
  · exact ⟨fun _ ↦ Or.inl hX0, fun _ ↦ Or.inl hX0⟩
  · constructor
    · rintro (h0 | ⟨_, hss, hph⟩)
      · exact (hX0 h0).elim
      · have hX_eps := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hW hab0 hab hss hX0
        rw [hph] at hX_eps
        have ha'_le : a' ≤ φ - ε := by
          dsimp [a']
          linarith
        have hb'_ge : φ + ε ≤ b' := by
          dsimp [b']
          linarith
        have hX_a'b' : P₀.sliceIoc a' b' X := sliceIoc_mono P₀ ha'_le hb'_ge hX_eps
        have hph' : thinLiftedPhase W cl a' b' X = φ :=
          (thinLiftedPhase_eq_of_overlap σ₀ hε0 hε1 hW hb'a'0 hb'a' hab0 hab hX_a'b' hss.1 hX0
            ).trans hph
        refine Or.inr ⟨hX0, ⟨hX_a'b', fun A B f g k hΔ hA' hB' hzA hzB ↦ ?_⟩, hph'⟩
        have hA_ab : P₀.sliceIoc a b A := sliceIoc_mono P₀ ha hb hA'
        have hB_ab : P₀.sliceIoc a b B := sliceIoc_mono P₀ ha hb hB'
        rw [thinLiftedPhase_eq_of_overlap σ₀ hε0 hε1 hW hb'a'0 hb'a' hab0 hab hA' hA_ab hzA,
          thinLiftedPhase_eq_of_overlap σ₀ hε0 hε1 hW hb'a'0 hb'a' hab0 hab hB' hB_ab hzB]
        exact hss.2 f g k hΔ hA_ab hB_ab hzA hzB
    · rintro (h0 | ⟨_, hss', hph'⟩)
      · exact (hX0 h0).elim
      · have hX_eps :=
          mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hW hb'a'0 hb'a' hss' hX0
        rw [hph'] at hX_eps
        have hX_a'b' : P₀.sliceIoc a' b' X := hss'.1
        have hX_ab : P₀.sliceIoc a b X := sliceIoc_mono P₀ ha hb hX_a'b'
        have hph : thinLiftedPhase W cl a b X = φ :=
          (thinLiftedPhase_eq_of_overlap σ₀ hε0 hε1 hW hab0 hab hb'a'0 hb'a' hX_ab hX_a'b' hX0
            ).trans hph'
        obtain ⟨T, hT_obj, _⟩ :=
          exists_thin_harderNarasimhan σ₀ Γ hv hε0 hε1 hW hab0 hab hX_ab
        have hm : 0 < T.length := by
          by_contra hle0
          have hlen0 : T.length = 0 := by omega
          exact hX0 (((Fin.ext hlen0 : Fin.last T.length = 0) ▸ T.isZero_zero).of_iso
            T.isoLast.symm)
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlen1 | hlen2
        · have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
            (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
          let e : T.grade ⟨0, hm⟩ ≅ X :=
            (asIso (T.mor₂ ⟨0, hm⟩)).symm ≪≫
              eqToIso (congr_arg T.obj
                (Fin.ext hlen1 : ⟨1, Nat.succ_lt_succ hm⟩ = Fin.last T.length)) ≪≫
              T.isoLast
          have hmem_X := (thinDeformedSlice σ₀ W a b (T.phase ⟨0, hm⟩)).prop_of_iso e
            (T.grade_mem ⟨0, hm⟩)
          rcases hmem_X with h0 | ⟨_, hss_X, _⟩
          · exact (hX0 h0).elim
          · exact Or.inr ⟨hX0, hss_X, hph⟩
        · exfalso
          have mem_heart_ab {Z : D} (hZ : P₀.sliceIoc a b Z) : (P₀.tStructure a).heart Z := by
            rw [P₀.tStructure_heart a]
            exact sliceIoc_mono P₀ le_rfl (by linarith) hZ
          obtain ⟨Q₀, f₀, g₀, k₀, TQ₀, hlen₀, hΔ₀, hph₀⟩ :=
            T.exists_split_triangle 1 (Nat.le_of_lt hlen2)
          let G₀ := T.obj ⟨1, Nat.succ_lt_succ hm⟩
          have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
            (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
          let e₀ : G₀ ≅ T.grade ⟨0, hm⟩ := asIso (T.mor₂ ⟨0, hm⟩)
          obtain ⟨hgr₀_ss, hgr₀_ph⟩ := thinTower_grade_props σ₀ W a b T ⟨0, hm⟩
          have hG₀_ab : P₀.sliceIoc a b G₀ := hT_obj ⟨1, Nat.succ_lt_succ hm⟩
          have hzG₀ : ¬ IsZero G₀ := fun hZ ↦ T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm)
          have hQ₀_ab : P₀.sliceIoc a b Q₀ :=
            (thinTower_obj_mem_sliceIoc_of_grades TQ₀
              (fun r ↦ (thinTower_grade_props σ₀ W a b TQ₀ r).1.1)).2
          let G₀H : (P₀.tStructure a).heart.FullSubcategory := ⟨G₀, mem_heart_ab hG₀_ab⟩
          let XH : (P₀.tStructure a).heart.FullSubcategory := ⟨X, mem_heart_ab hX_ab⟩
          let Q₀H : (P₀.tStructure a).heart.FullSubcategory := ⟨Q₀, mem_heart_ab hQ₀_ab⟩
          let f₀H : G₀H ⟶ XH := ObjectProperty.homMk f₀
          let g₀H : XH ⟶ Q₀H := ObjectProperty.homMk g₀
          have hSES₀ : (ShortComplex.mk f₀H g₀H
              (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ _ hΔ₀))).ShortExact :=
            ((P₀.tStructure a).heart_shortExact_iff_exists_distTriang _).mpr ⟨k₀, hΔ₀⟩
          have : Mono f₀H := hSES₀.mono_f
          have hθ₁ : (φ + ε - a) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hX_θ₁ : P₀.sliceIoc a (a + (φ + ε - a)) XH.obj := by
            rw [add_sub_cancel]
            exact sliceIoc_mono P₀ (by linarith) le_rfl hX_eps
          have hG₀_upper : P₀.sliceIoc a (φ + ε) G₀ := by
            have hsub := heart_subobject_mem_sliceIoc P₀ hθ₁ f₀H hX_θ₁
            rwa [add_sub_cancel] at hsub
          have hG₀_bd :=
            thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW hab0 hab hG₀_ab hzG₀
          let TG₀ := (P₀.exists_harderNarasimhan G₀).some
          have hmG₀ : 0 < TG₀.length := (P₀.tower_length_pos_iff TG₀).mpr hzG₀
          have hG₀_top_le : P₀.topPhase G₀ hzG₀ ≤ φ + ε := by
            rw [P₀.topPhase_eq_tower_phase hzG₀ TG₀]
            exact (tower_phase_mem_Ioc_of_sliceIoc P₀ hG₀_upper TG₀ ⟨0, hmG₀⟩).2
          have hG₀_ph : thinLiftedPhase W cl a b G₀ = T.phase ⟨0, hm⟩ :=
            (thinLiftedPhase_congr_iso W cl a b e₀).trans hgr₀_ph
          have hph0_lt : T.phase ⟨0, hm⟩ < φ + 2 * ε := by
            linarith [hG₀_bd.2, hG₀_top_le, hG₀_ph]
          let lastIdx : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
          have hsucc : T.obj lastIdx.succ = T.obj (Fin.last T.length) := by
            refine congr_arg T.obj (Fin.ext ?_)
            dsimp [lastIdx]
            omega
          have hΔ_last : Triangle.mk (T.mor₁ lastIdx ≫ eqToHom hsucc ≫ T.isoLast.hom)
              (T.isoLast.inv ≫ eqToHom hsucc.symm ≫ T.mor₂ lastIdx)
              (T.mor₃ lastIdx) ∈ distTriang D :=
            isomorphic_distinguished _ (T.distinguished lastIdx) _
              (Triangle.isoMk _ _ (Iso.refl _) (T.isoLast.symm ≪≫ eqToIso hsucc.symm) (Iso.refl _)
                (by simp [Category.assoc]) (by simp [Category.assoc]) (by simp))
          obtain ⟨hgrL_ss, hgrL_ph⟩ := thinTower_grade_props σ₀ W a b T lastIdx
          let EpreH : (P₀.tStructure a).heart.FullSubcategory :=
            ⟨T.obj lastIdx.castSucc, mem_heart_ab (hT_obj lastIdx.castSucc)⟩
          let GrLH : (P₀.tStructure a).heart.FullSubcategory :=
            ⟨T.grade lastIdx, mem_heart_ab hgrL_ss.1⟩
          let uLH : EpreH ⟶ XH :=
            ObjectProperty.homMk (T.mor₁ lastIdx ≫ eqToHom hsucc ≫ T.isoLast.hom)
          let pLH : XH ⟶ GrLH :=
            ObjectProperty.homMk (T.isoLast.inv ≫ eqToHom hsucc.symm ≫ T.mor₂ lastIdx)
          have hSESL : (ShortComplex.mk uLH pLH
              (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ _ hΔ_last))).ShortExact :=
            ((P₀.tStructure a).heart_shortExact_iff_exists_distTriang _).mpr
              ⟨T.mor₃ lastIdx, hΔ_last⟩
          have : Epi pLH := hSESL.epi_g
          have hθ₂ : (φ - ε - a) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hX_θ₂ : P₀.sliceIoi (a + (φ - ε - a)) XH.obj := by
            rw [add_sub_cancel]
            exact hX_eps.1
          have hGrL_lower : P₀.sliceIoi (φ - ε) (T.grade lastIdx) := by
            have hquot := heart_quotient_mem_sliceIoi P₀ hθ₂ pLH hX_θ₂
            rwa [add_sub_cancel] at hquot
          have hzGrL := T.not_isZero_grade lastIdx
          have hGrL_bd :=
            thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW hab0 hab hgrL_ss.1 hzGrL
          let TGrL := (P₀.exists_harderNarasimhan (T.grade lastIdx)).some
          have hmGrL : 0 < TGrL.length := (P₀.tower_length_pos_iff TGrL).mpr hzGrL
          have hGrL_bot_gt : φ - ε < P₀.botPhase (T.grade lastIdx) hzGrL := by
            rw [P₀.botPhase_eq_tower_phase hzGrL TGrL]
            obtain ⟨T₁, hT₁⟩ := hGrL_lower
            rw [P₀.tower_phase_eq TGrL T₁ ⟨TGrL.length - 1, Nat.sub_lt hmGrL zero_lt_one⟩]
            exact hT₁ _
          have hphL_gt : φ - 2 * ε < T.phase lastIdx := by
            linarith [hGrL_bd.1, hGrL_bot_gt, hgrL_ph]
          have hph_all (j : Fin T.length) : φ - 2 * ε < T.phase j ∧ T.phase j < φ + 2 * ε :=
            ⟨hphL_gt.trans_le (T.phase_strictAnti.antitone
              (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))),
              (T.phase_strictAnti.antitone
                (Fin.mk_le_mk.mpr (Nat.zero_le j.1))).trans_lt hph0_lt⟩
          have hG₀_a'b' : P₀.sliceIoc a' b' G₀ := by
            have hgr0_eps := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hW hab0 hab
              hgr₀_ss (T.not_isZero_grade ⟨0, hm⟩)
            rw [hgr₀_ph] at hgr0_eps
            have ha0 : a' ≤ T.phase ⟨0, hm⟩ - ε := by
              dsimp [a']
              linarith [(hph_all ⟨0, hm⟩).1]
            have hb0 : T.phase ⟨0, hm⟩ + ε ≤ b' := by
              dsimp [b']
              linarith [(hph_all ⟨0, hm⟩).2]
            exact (P₀.sliceIoc a' b').prop_of_iso e₀.symm (sliceIoc_mono P₀ ha0 hb0 hgr0_eps)
          have hQ₀_a'b' : P₀.sliceIoc a' b' Q₀ := by
            refine (thinTower_obj_mem_sliceIoc_of_grades TQ₀ (fun r ↦ ?_)).2
            obtain ⟨hgr_r_ss, hgr_r_ph⟩ := thinTower_grade_props σ₀ W a b TQ₀ r
            have hgr_r_eps := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hW hab0 hab
              hgr_r_ss (TQ₀.not_isZero_grade r)
            rw [hgr_r_ph, hph₀ r] at hgr_r_eps
            have har : a' ≤ T.phase ⟨1 + r.1, by omega⟩ - ε := by
              dsimp [a']
              linarith [(hph_all ⟨1 + r.1, by omega⟩).1]
            have hbr : T.phase ⟨1 + r.1, by omega⟩ + ε ≤ b' := by
              dsimp [b']
              linarith [(hph_all ⟨1 + r.1, by omega⟩).2]
            exact sliceIoc_mono P₀ har hbr hgr_r_eps
          have hmQ₀ : 0 < TQ₀.length := by omega
          obtain ⟨hzQ₀, hQ₀_ph_le⟩ :=
            thinTower_not_isZero_and_phase_le_top σ₀ hε0 hε1 hW hab0 hab TQ₀ hmQ₀
          have hQ₀_lt_G₀ : thinLiftedPhase W cl a b Q₀ < thinLiftedPhase W cl a b G₀ := by
            have h1_lt_0 : T.phase ⟨1, hlen2⟩ < T.phase ⟨0, hm⟩ :=
              T.phase_strictAnti (Fin.mk_lt_mk.mpr zero_lt_one)
            have hphQ0 : TQ₀.phase ⟨0, hmQ₀⟩ = T.phase ⟨1, hlen2⟩ := by
              simpa using hph₀ ⟨0, hmQ₀⟩
            linarith [hQ₀_ph_le, hphQ0, h1_lt_0, hG₀_ph]
          have hle_a'b' := hss'.2 f₀ g₀ k₀ hΔ₀ hG₀_a'b' hQ₀_a'b' hzG₀ hzQ₀
          rw [thinLiftedPhase_eq_of_overlap σ₀ hε0 hε1 hW hb'a'0 hb'a' hab0 hab
              hG₀_a'b' hG₀_ab hzG₀,
            thinLiftedPhase_eq_of_overlap σ₀ hε0 hε1 hW hb'a'0 hb'a' hab0 hab
              hQ₀_a'b' hQ₀_ab hzQ₀] at hle_a'b'
          linarith [hQ₀_lt_G₀, hle_a'b']

end CategoryTheory.Triangulated
