module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenPieri

/-!
# Integrable Alcove Module Families and Rational Hopf-Link Identities for $\mathfrak{so}_{2r}$

Constructs rational `WordIdemFamily` realizations across the entire level-$k$ parameter interval
$(0, 1/(k + 2r - 2)]$ for every integrable weight $w \in P_+^k(\mathfrak{so}_{2r})$ ($r \ge 4$,
$k \ge 1$), and establishes exact double-braiding right partial traces, quantum dimensions,
affine-wall quantum-dimension vanishing, ribbon twists, and Hopf-link evaluations matching the
Kac--Peterson $S$-matrix.

## Main declarations

- `unitFamily`, `minFamily`: base `WordIdemFamily`s for the trivial word `[]` and minuscule
  singletons `[G]`.
- `pieriSplit_vec`, `pieriSplit_spin`: rational Pieri splitting specializations on
  `Set.Ioc 0 (1 / soEvenModulus r k)` driven by `vecPieri_central_sep` and `spinPieri_central_sep`.
- `exists_alcoveFamily`, `alcoveWord`, `alcoveFamily`: inductive construction of a
  `WordIdemFamily` for every alcove weight `w : soEvenAlcove r k`.
- `rightPartialTrace_conj_left`, `rightPartialTrace_slide_right`,
  `rightPartialTrace_retract_right`: categorical naturality and cyclicity of right partial trace.
- `WordIdemFamily.centralAction_eq_smul`: rational analytic continuation of the double-braiding
  right partial trace between any two `WordIdemFamily`s.
- `alcoveFamily_rightDim`, `wallFamily_rightDim`, `alcoveFamily_hopfLink`, `alcoveFamily_twist`:
  exact specialization of quantum dimensions, wall vanishing, Hopf links, and ribbon twists at
  $t = 1 / (k + 2r - 2)$.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing

/-! ### Section 1: Base `WordIdemFamily`s (`unitFamily` and `minFamily`) -/

/-- Reindex a `WordIdemFamily` along an equality of highest weights. -/
noncomputable def WordIdemFamily.congrWt {r : ℕ} {hr : 4 ≤ r} {S : Set ℝ}
    {L : List (MinusculeRep r)} {w₁ w₂ : SoEvenWt r}
    {hw₁ : soEvenDominant r w₁} (hw₂ : soEvenDominant r w₂) (h : w₁ = w₂)
    (F : WordIdemFamily hr S L w₁ hw₁) : WordIdemFamily hr S L w₂ hw₂ := by
  subst h; exact F

/-- Reindex a `WordIdemFamily` along an equality of minuscule words. -/
noncomputable def WordIdemFamily.congrWord {r : ℕ} {hr : 4 ≤ r} {S : Set ℝ}
    {L₁ L₂ : List (MinusculeRep r)} {w : SoEvenWt r} {hw : soEvenDominant r w}
    (h : L₁ = L₂) (F : WordIdemFamily hr S L₁ w hw) : WordIdemFamily hr S L₂ w hw := by
  subst h; exact F

/-- The highest weight `G.wt G.pMax` of any minuscule representation is dominant. -/
lemma MinusculeRep.pMax_dominant {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r) :
    soEvenDominant r (G.wt G.pMax) := by
  intro i
  rw [G.cartan_eq i G.pMax]
  have hnone : G.eStep i G.pMax = none := by
    cases he : G.eStep i G.pMax with
    | none => rfl
    | some q =>
      have hmax := G.ht_le_max q
      have hq : soEvenInner4 (G.wt q).1 (soEvenFourRho r).1 =
          soEvenInner4 (G.wt G.pMax).1 (soEvenFourRho r).1 + 8 := by
        rw [G.eStep_wt i G.pMax q he, AddSubgroup.coe_add, soEvenInner4_add_left,
          soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
          soEvenCartanPair_fourRho hr]
        ring
      omega
  rw [hnone]
  cases G.fStep i G.pMax <;> simp

/-- Every weight `G.wt p` of a minuscule representation lies in `G.wt G.pMax - Q⁺`. -/
lemma MinusculeRep.pMax_sub_wt_mem_posRootCone {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r) :
    ∀ p : G.idx, ∃ c : Fin r → ℕ, G.wt G.pMax - G.wt p = degWt r c := by
  let gap : G.idx → ℕ := fun p ↦
    (soEvenInner4 (G.wt G.pMax).1 (soEvenFourRho r).1 -
      soEvenInner4 (G.wt p).1 (soEvenFourRho r).1).toNat
  suffices h : ∀ n : ℕ, ∀ p : G.idx, gap p ≤ n →
      ∃ c : Fin r → ℕ, G.wt G.pMax - G.wt p = degWt r c from
    fun p ↦ h (gap p) p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    have hge : soEvenInner4 (G.wt G.pMax).1 (soEvenFourRho r).1 ≤
        soEvenInner4 (G.wt p).1 (soEvenFourRho r).1 := by
      have hle := G.ht_le_max p
      dsimp only [gap] at hp
      omega
    by_cases heq : p = G.pMax
    · subst heq; exact ⟨0, by rw [sub_self, degWt_zero]⟩
    · obtain ⟨i, hi⟩ := G.unique_hw p heq
      cases he : G.eStep i p with
      | none => simp [he] at hi
      | some q =>
        have hq : soEvenInner4 (G.wt q).1 (soEvenFourRho r).1 =
            soEvenInner4 (G.wt p).1 (soEvenFourRho r).1 + 8 := by
          rw [G.eStep_wt i p q he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
            soEvenCartanPair_fourRho hr]
          ring
        have hmax := G.ht_le_max q
        omega
  | succ n ih =>
    intro p hp
    by_cases heq : p = G.pMax
    · subst heq; exact ⟨0, by rw [sub_self, degWt_zero]⟩
    · obtain ⟨i, hi⟩ := G.unique_hw p heq
      cases he : G.eStep i p with
      | none => simp [he] at hi
      | some q =>
        have hq : soEvenInner4 (G.wt q).1 (soEvenFourRho r).1 =
            soEvenInner4 (G.wt p).1 (soEvenFourRho r).1 + 8 := by
          rw [G.eStep_wt i p q he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
            soEvenCartanPair_fourRho hr]
          ring
        have hmax := G.ht_le_max q
        have hgapq : gap q ≤ n := by
          dsimp only [gap] at hp ⊢
          omega
        obtain ⟨c, hc⟩ := ih q hgapq
        refine ⟨c + Pi.single i 1, ?_⟩
        rw [degWt_add, degWt_single, ← hc, G.eStep_wt i p q he]
        abel

private lemma finrank_range_wtProj_nil {r : ℕ} (μ : SoEvenWt r) :
    Module.finrank ℂ (LinearMap.range (tensorWordWtProj ([] : List (MinusculeRep r)) μ)) =
      if μ = 0 then 1 else 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    have hid : tensorWordWtProj ([] : List (MinusculeRep r)) 0 = LinearMap.id := by
      apply LinearMap.ext; intro v; funext p
      rw [tensorWordWtProj_apply, LinearMap.id_apply]
      change (if (0 : SoEvenWt r) = 0 then v p else 0) = v p
      simp
    rw [hid, LinearMap.range_id, finrank_top, Module.finrank_fintype_fun_eq_card]
    simp
  · have h0 : tensorWordWtProj ([] : List (MinusculeRep r)) μ = 0 := by
      apply LinearMap.ext; intro v; funext p
      rw [tensorWordWtProj_apply, LinearMap.zero_apply, Pi.zero_apply]
      change (if (0 : SoEvenWt r) = μ then v p else 0) = 0
      simp [Ne.symm hμ]
    rw [h0, LinearMap.range_zero, finrank_bot]
    simp [hμ]

private lemma finrank_range_wtProj_singleton {r : ℕ} (G : MinusculeRep r) (μ : SoEvenWt r) :
    Module.finrank ℂ (LinearMap.range (tensorWordWtProj [G] μ)) =
      if ∃ p : G.idx, G.wt p = μ then 1 else 0 := by
  classical
  by_cases hμ : ∃ p : G.idx, G.wt p = μ
  · rcases hμ with ⟨p₀, hp₀⟩
    have hite : (if ∃ p : G.idx, G.wt p = μ then 1 else 0) = 1 := by
      simp [show ∃ p : G.idx, G.wt p = μ from ⟨p₀, hp₀⟩]
    rw [hite]
    have hspan : LinearMap.range (tensorWordWtProj [G] μ) =
        Submodule.span ℂ ({(Pi.single (p₀, ()) (1 : ℂ) : TensorWordIdx [G] → ℂ)} : Set _) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hveq : tensorWordWtProj [G] μ v = v (p₀, ()) • Pi.single (p₀, ()) (1 : ℂ) := by
          funext ⟨p, u⟩
          cases u
          rw [tensorWordWtProj_apply, Pi.smul_apply, smul_eq_mul]
          have hwt : tensorWordWt [G] (p, ()) = G.wt p := add_zero (G.wt p)
          rw [hwt]
          by_cases hp : p = p₀
          · subst hp; simp [hp₀]
          · have hne : G.wt p ≠ μ := fun h ↦ hp (G.wt_inj (h.trans hp₀.symm))
            have hpne : (p, ()) ≠ (p₀, ()) := fun h ↦ hp (Prod.mk.inj h).1
            simp [hne, Pi.single_eq_of_ne hpne]
        rw [hveq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨Pi.single (p₀, ()) 1, ?_⟩
        funext ⟨p, u⟩
        cases u
        rw [tensorWordWtProj_apply]
        have hwt : tensorWordWt [G] (p, ()) = G.wt p := add_zero (G.wt p)
        rw [hwt]
        by_cases hp : p = p₀
        · subst hp; simp [hp₀]
        · have hpne : (p, ()) ≠ (p₀, ()) := fun h ↦ hp (Prod.mk.inj h).1
          simp [Pi.single_eq_of_ne hpne]
    rw [hspan]
    have hne0 : (Pi.single (p₀, ()) (1 : ℂ) : TensorWordIdx [G] → ℂ) ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (p₀, ()))
    exact finrank_span_singleton hne0
  · have hite : (if ∃ p : G.idx, G.wt p = μ then 1 else 0) = 0 := by simp [hμ]
    rw [hite]
    have h0 : tensorWordWtProj [G] μ = 0 := by
      apply LinearMap.ext; intro v; funext ⟨p, u⟩
      cases u
      rw [tensorWordWtProj_apply, LinearMap.zero_apply, Pi.zero_apply]
      have hwt : tensorWordWt [G] (p, ()) = G.wt p := add_zero (G.wt p)
      rw [hwt]
      have hne : G.wt p ≠ μ := fun h ↦ hμ ⟨p, h⟩
      simp [hne]
    rw [h0, LinearMap.range_zero, finrank_bot]

private lemma twistWordExt_nil_eq {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : qDiff t ≠ 0) :
    twistWordExt ([] : List (MinusculeRep r)) t = twistVal r 0 t • LinearMap.id := by
  let X := tensorWordMod hr t ht ([] : List (MinusculeRep r))
  let x₀ : X.carrier := (tensorWordEquiv hr t ht []).symm (Pi.single () 1)
  have hx₀_wt : X.wtProj 0 x₀ = x₀ := by
    have h := tensorWordEquiv_symm_wtProj hr t ht ([] : List (MinusculeRep r)) 0 ()
    change X.wtProj 0 x₀ = if (0 : SoEvenWt r) = 0 then x₀ else 0 at h
    simpa only [↓reduceIte] using h
  have hx₀_E : ∀ i : Fin r, X.opE i x₀ = 0 := fun _ ↦ rfl
  apply (Pi.basisFun ℂ (TensorWordIdx ([] : List (MinusculeRep r)))).ext; intro u
  cases u
  rw [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have htw := twistWordExt_hw_eigenvalue ([] : List (MinusculeRep r)) hr t ht hx₀_wt hx₀_E
  rw [LinearEquiv.apply_symm_apply] at htw
  exact htw

private lemma centralWordExt_nil_eq {r : ℕ} (hr : 2 ≤ r) (H : MinusculeRep r)
    {t : ℝ} (ht : qDiff t ≠ 0) :
    centralWordExt ([] : List (MinusculeRep r)) H t = centralChar r H 0 t • LinearMap.id := by
  apply (Pi.basisFun ℂ (TensorWordIdx ([] : List (MinusculeRep r)))).ext; intro u
  cases u
  rw [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have hx₀_wt : (tensorWordMod hr t ht ([] : List (MinusculeRep r))).wtProj 0
        ((tensorWordEquiv hr t ht ([] : List (MinusculeRep r))).symm (Pi.single () (1 : ℂ))) =
      (tensorWordEquiv hr t ht ([] : List (MinusculeRep r))).symm (Pi.single () (1 : ℂ)) := by
    have h := tensorWordEquiv_symm_wtProj hr t ht ([] : List (MinusculeRep r)) 0 ()
    change _ = if (0 : SoEvenWt r) = 0 then _ else 0 at h
    simpa only [↓reduceIte] using h
  have hx₀_E : ∀ i : Fin r, (tensorWordMod hr t ht ([] : List (MinusculeRep r))).opE i
      ((tensorWordEquiv hr t ht ([] : List (MinusculeRep r))).symm (Pi.single () (1 : ℂ))) = 0 :=
    fun _ ↦ rfl
  have hch := centralWordExt_hw_eigenvalue ([] : List (MinusculeRep r)) H hr t ht hx₀_wt hx₀_E
  rw [LinearEquiv.apply_symm_apply] at hch
  convert hch using 2

private lemma tensorWordMod_singleton_end_eq_smul {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r)
    {t : ℝ} (ht : qDiff t ≠ 0)
    (f : tensorWordMod hr t ht [G] ⟶ tensorWordMod hr t ht [G]) :
    ∃ c : ℂ, f = c • 𝟙 (tensorWordMod hr t ht [G]) := by
  let e : tensorWordMod hr t ht [G] ≅ G.toSoEvenMod hr t ht := ρ_ (G.toSoEvenMod hr t ht)
  obtain ⟨c, hc⟩ := G.toSoEvenMod_end_eq_smul (e.inv ≫ f ≫ e.hom)
  refine ⟨c, ?_⟩
  calc f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    _ = e.hom ≫ (c • 𝟙 (G.toSoEvenMod hr t ht)) ≫ e.inv := by rw [hc]
    _ = c • 𝟙 (tensorWordMod hr t ht [G]) := by simp

private lemma tensorWordMod_singleton_hw {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r)
    {t : ℝ} (ht : qDiff t ≠ 0) :
    let X := tensorWordMod hr t ht [G]
    let x₀ : X.carrier := (tensorWordEquiv hr t ht [G]).symm (Pi.single (G.pMax, ()) 1)
    X.wtProj (G.wt G.pMax) x₀ = x₀ ∧ ∀ i : Fin r, X.opE i x₀ = 0 := by
  intro X x₀
  have hwt : tensorWordWt [G] (G.pMax, ()) = G.wt G.pMax := add_zero (G.wt G.pMax)
  refine ⟨?_, fun i ↦ ?_⟩
  · have h := tensorWordEquiv_symm_wtProj hr t ht [G] (G.wt G.pMax) (G.pMax, ())
    simpa [X, x₀, hwt] using h
  · have hE := congrArg
      (fun g : (TensorWordIdx [G] → ℂ) →ₗ[ℂ] (TensorWordIdx [G] → ℂ) ↦
        g (Pi.single (G.pMax, ()) (1 : ℂ)))
      (tensorWordOpEExt_eq_opE [G] hr t ht i)
    have hnone : G.eStep i G.pMax = none := by
      cases he : G.eStep i G.pMax with
      | none => rfl
      | some q =>
        have hmax := G.ht_le_max q
        have hq : soEvenInner4 (G.wt q).1 (soEvenFourRho r).1 =
            soEvenInner4 (G.wt G.pMax).1 (soEvenFourRho r).1 + 8 := by
          rw [G.eStep_wt i G.pMax q he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
            soEvenCartanPair_fourRho hr]
          ring
        omega
    have hop0 : tensorWordOpEExt [G] t i (Pi.single (G.pMax, ()) 1) = 0 := by
      change (kroneckerMap (G.opE i) (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (G.opKInvExt t i) (tensorWordOpEExt [] t i)) (Pi.single (G.pMax, ()) 1) = 0
      rw [LinearMap.add_apply]
      funext ⟨p, u⟩
      rw [Pi.add_apply, Pi.zero_apply, kroneckerMap_single_apply, kroneckerMap_single_apply]
      have hGE : G.opE i (Pi.single G.pMax (1 : ℂ)) = 0 := by
        change partialStepOp (G.eStep i) (Pi.single G.pMax (1 : ℂ)) = 0
        rw [partialStepOp_single, hnone]
      have hnilE : tensorWordOpEExt ([] : List (MinusculeRep r)) t i (Pi.single () (1 : ℂ)) = 0 :=
        rfl
      rw [hGE, hnilE, Pi.zero_apply, Pi.zero_apply, zero_mul, mul_zero, add_zero]
    rw [hop0] at hE
    exact (tensorWordEquiv hr t ht [G]).injective (by
      simpa [X, x₀, map_zero] using hE.symm)

private lemma twistWordExt_singleton_eq {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r)
    {t : ℝ} (ht : qDiff t ≠ 0) :
    twistWordExt [G] t = twistVal r (G.wt G.pMax) t • LinearMap.id := by
  let X := tensorWordMod hr t ht [G]
  obtain ⟨c, hc⟩ := tensorWordMod_singleton_end_eq_smul hr G ht
    (TauCeti.BalancedCategory.twist.hom.app X)
  have htw_eq : twistWordExt [G] t = c • LinearMap.id := by
    rw [twistWordExt_eq_twist [G] hr t ht, hc, toWordMap_smul, toWordMap_id]
  obtain ⟨hx₀_wt, hx₀_E⟩ := tensorWordMod_singleton_hw hr G ht
  have hhw := twistWordExt_hw_eigenvalue [G] hr t ht hx₀_wt hx₀_E
  rw [htw_eq, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at hhw
  have hceq : c = twistVal r (G.wt G.pMax) t := by
    have hpt := congrFun hhw (G.pMax, ())
    simpa only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using hpt
  rw [htw_eq, hceq]

private lemma centralWordExt_singleton_eq {r : ℕ} (hr : 2 ≤ r) (G H : MinusculeRep r)
    {t : ℝ} (ht : qDiff t ≠ 0) :
    centralWordExt [G] H t = centralChar r H (G.wt G.pMax) t • LinearMap.id := by
  let X := tensorWordMod hr t ht [G]
  let Y := tensorWordMod hr t ht [H]
  obtain ⟨c, hc⟩ := tensorWordMod_singleton_end_eq_smul hr G ht
    (SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom))
  have hch_eq : centralWordExt [G] H t = c • LinearMap.id := by
    rw [centralWordExt_eq [G] H hr t ht, hc, toWordMap_smul, toWordMap_id]
  obtain ⟨hx₀_wt, hx₀_E⟩ := tensorWordMod_singleton_hw hr G ht
  have hhw := centralWordExt_hw_eigenvalue [G] H hr t ht hx₀_wt hx₀_E
  rw [hch_eq, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at hhw
  have hceq : c = centralChar r H (G.wt G.pMax) t := by
    have hpt := congrFun hhw (G.pMax, ())
    simpa only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using hpt
  rw [hch_eq, hceq]

private lemma classicalChar_zero_eq {r : ℕ} (hr : 4 ≤ r) (μ : SoEvenWt r) :
    classicalChar r hr 0 (soEvenDominant_zero r) μ = if μ = 0 then 1 else 0 := by
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos one_pos (by positivity)
  have hseq_lt1 : ∀ n, seq n < 1 := fun n ↦ by
    rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact Filter.Tendsto.div_atTop tendsto_const_nhds h1
  have h := limit_submod_char_eq hr ([] : List (MinusculeRep r)) 0 (soEvenDominant_zero r)
    seq hseq_pos hseq_tend (fun _ ↦ ⊤)
    (fun _ ↦ ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩)
    (fun n v _ ↦ by
      have ht := qDiff_ne_zero_of_Ioo (hseq_pos n) (hseq_lt1 n)
      rw [twistWordExt_nil_eq (by omega) ht, LinearMap.smul_apply, LinearMap.id_apply])
    (fun u ↦ if u = 0 then 1 else 0)
    (fun _ u ↦ by rw [top_inf_eq, finrank_range_wtProj_nil])
    (by simp)
    (fun u hu ↦ by
      have hu0 : u = 0 := by by_contra hne; simp [hne] at hu
      subst hu0; exact ⟨0, by rw [sub_self, degWt_zero]⟩)
    μ
  exact h.symm

private lemma classicalChar_min_eq {r : ℕ} (hr : 4 ≤ r) (G : MinusculeRep r) (μ : SoEvenWt r) :
    classicalChar r hr (G.wt G.pMax) (G.pMax_dominant (by omega)) μ =
      if ∃ p : G.idx, G.wt p = μ then 1 else 0 := by
  classical
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos one_pos (by positivity)
  have hseq_lt1 : ∀ n, seq n < 1 := fun n ↦ by
    rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact Filter.Tendsto.div_atTop tendsto_const_nhds h1
  have h := limit_submod_char_eq hr [G] (G.wt G.pMax) (G.pMax_dominant (by omega))
    seq hseq_pos hseq_tend (fun _ ↦ ⊤)
    (fun _ ↦ ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩)
    (fun n v _ ↦ by
      have ht := qDiff_ne_zero_of_Ioo (hseq_pos n) (hseq_lt1 n)
      rw [twistWordExt_singleton_eq (by omega) G ht, LinearMap.smul_apply, LinearMap.id_apply])
    (fun u ↦ if ∃ p : G.idx, G.wt p = u then 1 else 0)
    (fun _ u ↦ by rw [top_inf_eq, finrank_range_wtProj_singleton])
    (by simp)
    (fun u hu ↦ by
      have hex : ∃ p : G.idx, G.wt p = u := by by_contra hno; simp [hno] at hu
      rcases hex with ⟨p, rfl⟩
      exact G.pMax_sub_wt_mem_posRootCone (by omega) p)
    μ
  exact h.symm

/-- The trivial `WordIdemFamily` on the empty word `[]` realizing the vacuum weight `0`. -/
noncomputable def unitFamily {r : ℕ} (hr : 4 ≤ r) {b : ℝ} (hb1 : b < 1) :
    WordIdemFamily hr (Set.Ioc 0 b) [] 0 (soEvenDominant_zero r) where
  proj _ := LinearMap.id
  isRational := isRationalPiFamily_const _ LinearMap.id
  idem _ _ := LinearMap.comp_id _
  comm_wtProj _ _ _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  comm_opE _ _ _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  comm_opF _ _ _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  twist_eq t htS := by
    have ht := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [LinearMap.comp_id, twistWordExt_nil_eq (by omega) ht]
  central_eq t htS H := by
    have ht := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [LinearMap.comp_id, centralWordExt_nil_eq (by omega) H ht]
  wtSpace_finrank _ _ μ := by
    rw [LinearMap.range_id, top_inf_eq, finrank_range_wtProj_nil, classicalChar_zero_eq hr]

/-- The minuscule `WordIdemFamily` on a singleton word `[G]` realizing `G.wt G.pMax`. -/
noncomputable def minFamily {r : ℕ} (hr : 4 ≤ r) {b : ℝ} (hb1 : b < 1) (G : MinusculeRep r) :
    WordIdemFamily hr (Set.Ioc 0 b) [G] (G.wt G.pMax) (G.pMax_dominant (by omega)) where
  proj _ := LinearMap.id
  isRational := isRationalPiFamily_const _ LinearMap.id
  idem _ _ := LinearMap.comp_id _
  comm_wtProj _ _ _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  comm_opE _ _ _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  comm_opF _ _ _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  twist_eq t htS := by
    have ht := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [LinearMap.comp_id, twistWordExt_singleton_eq (by omega) G ht]
  central_eq t htS H := by
    have ht := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [LinearMap.comp_id, centralWordExt_singleton_eq (by omega) G H ht]
  wtSpace_finrank _ _ μ := by
    rw [LinearMap.range_id, top_inf_eq, finrank_range_wtProj_singleton, classicalChar_min_eq hr]

/-! ### Section 2: Level-$k$ Parameter Bounds and Specialized Pieri Splittings -/

lemma soEvenModulus_inv_pos {r k : ℕ} (hr : 4 ≤ r) :
    (0 : ℝ) < 1 / (soEvenModulus r k : ℝ) :=
  div_pos one_pos (Nat.cast_pos.mpr (soEvenModulus_pos hr))

lemma soEvenModulus_inv_lt_one {r k : ℕ} (hr : 4 ≤ r) :
    1 / (soEvenModulus r k : ℝ) < 1 := by
  have hm : 2 ≤ soEvenModulus r k := by rw [soEvenModulus_def]; omega
  rw [div_lt_one (Nat.cast_pos.mpr (soEvenModulus_pos hr))]
  exact_mod_cast (by omega : 1 < soEvenModulus r k)

lemma soEvenModulus_inv_mem {r k : ℕ} (hr : 4 ≤ r) :
    1 / (soEvenModulus r k : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / (soEvenModulus r k : ℝ)) :=
  ⟨soEvenModulus_inv_pos hr, le_rfl⟩

lemma qDiff_soEvenModulus_inv_ne_zero {r k : ℕ} (hr : 4 ≤ r) :
    qDiff (1 / (soEvenModulus r k : ℝ)) ≠ 0 :=
  qDiff_ne_zero_of_Ioo (soEvenModulus_inv_pos hr) (soEvenModulus_inv_lt_one hr)

/-- Vector Pieri splitting on `Set.Ioc 0 (1 / soEvenModulus r k)` for any alcove
`WordIdemFamily`. -/
theorem pieriSplit_vec {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) {L : List (MinusculeRep r)}
    (w : soEvenAlcove r k)
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L
      (soEvenAlcoveToWt w) (soEvenAlcove_dominant (by omega) w)) :
    let V := vecRep r (by omega)
    ∃ fam : ∀ (ν : SoEvenWt r) (hν : ν ∈ pieriSet r (soEvenAlcoveToWt w) V),
        WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
          (V :: L) ν (mem_pieriSet_iff.mp hν).1,
      (∀ t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)),
        ∀ ν₁ (h₁ : ν₁ ∈ pieriSet r (soEvenAlcoveToWt w) V)
          ν₂ (h₂ : ν₂ ∈ pieriSet r (soEvenAlcoveToWt w) V),
        ν₁ ≠ ν₂ → (fam ν₁ h₁).proj t ∘ₗ (fam ν₂ h₂).proj t = 0) ∧
      (∀ t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)),
        ∑ ν ∈ (pieriSet r (soEvenAlcoveToWt w) V).attach, (fam ν.1 ν.2).proj t =
          kroneckerMap (LinearMap.id : (V.idx → ℂ) →ₗ[ℂ] _) (F.proj t)) := by
  let V := vecRep r (by omega)
  let ops : Fin 3 → WordCentralOp r :=
    ![.twist, .central (spinPosRep r (by omega)), .central (spinNegRep r (by omega))]
  refine pieriSplit hr (soEvenModulus_inv_pos hr) (soEvenModulus_inv_lt_one hr) F V ops ?_
  intro ν₁ h₁ ν₂ h₂ hne t htS
  obtain ⟨_, p, hp⟩ := (mem_pieriSet_iff.mp h₁)
  obtain ⟨_, q, hq⟩ := (mem_pieriSet_iff.mp h₂)
  have hpq : p ≠ q := fun heq ↦ hne (hp.symm.trans (by rw [heq, hq]))
  have hsep := vecPieri_central_sep hr hk w htS hpq
  dsimp only at hsep
  rw [hp, hq] at hsep
  rcases hsep with htw | hsp | hsn
  · exact ⟨0, htw⟩
  · exact ⟨1, hsp⟩
  · exact ⟨2, hsn⟩

/-- Half-spin Pieri splitting on `Set.Ioc 0 (1 / soEvenModulus r k)` for `S_{s₂} ⊗ S_{s₁}`. -/
theorem pieriSplit_spin {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (s₁ s₂ : Bool) :
    let S₁ := spinRep r (by omega) s₁
    let S₂ := spinRep r (by omega) s₂
    ∃ fam : ∀ (ν : SoEvenWt r) (hν : ν ∈ pieriSet r (S₁.wt S₁.pMax) S₂),
        WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
          [S₂, S₁] ν (mem_pieriSet_iff.mp hν).1,
      (∀ t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)),
        ∀ ν₁ (h₁ : ν₁ ∈ pieriSet r (S₁.wt S₁.pMax) S₂)
          ν₂ (h₂ : ν₂ ∈ pieriSet r (S₁.wt S₁.pMax) S₂),
        ν₁ ≠ ν₂ → (fam ν₁ h₁).proj t ∘ₗ (fam ν₂ h₂).proj t = 0) ∧
      (∀ t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)),
        ∑ ν ∈ (pieriSet r (S₁.wt S₁.pMax) S₂).attach, (fam ν.1 ν.2).proj t =
          LinearMap.id) := by
  let S₁ := spinRep r (by omega) s₁
  let S₂ := spinRep r (by omega) s₂
  let ops : Fin 1 → WordCentralOp r := ![.central (vecRep r (by omega))]
  have hsplit := pieriSplit hr (soEvenModulus_inv_pos hr) (soEvenModulus_inv_lt_one hr)
    (minFamily hr (soEvenModulus_inv_lt_one hr) S₁) S₂ ops
    (fun ν₁ h₁ ν₂ h₂ hne t htS ↦ ⟨0, spinPieri_central_sep hr hk s₁ s₂ htS h₁ h₂ hne⟩)
  rcases hsplit with ⟨fam, horth, hsum⟩
  refine ⟨fam, horth, fun t htS ↦ ?_⟩
  rw [hsum t htS]
  exact kroneckerMap_id

/-! ### Section 3: Inductive Construction of `alcoveFamily` for All Alcove Weights -/

private def alcoveWtNorm {r k : ℕ} (w : soEvenAlcove r k) : ℕ :=
  ∑ a : Fin r, (w.1 a).natAbs

private lemma alcove_coord_nonneg {r k : ℕ} (hr : 4 ≤ r) (w : soEvenAlcove r k)
    (a : Fin r) (ha : a.1 < r - 1) : 0 ≤ w.1 a := by
  have hlt : a < ⟨r - 1, by omega⟩ := by change a.1 < r - 1; exact ha
  have hle := w.2.2.2.1 a ⟨r - 1, by omega⟩ hlt
  exact le_trans (abs_nonneg _) hle

private lemma alcove_eq_unit_of_zero {r k : ℕ} (hr : 4 ≤ r) (w : soEvenAlcove r k)
    (h0 : w.1 ⟨0, by omega⟩ = 0) : w = soEvenUnit r k := by
  apply Subtype.ext; funext a
  rw [soEvenUnit_val, Pi.zero_apply]
  by_cases ha0 : a.1 = 0
  · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
    rw [haeq, h0]
  · have hlt : (⟨0, by omega⟩ : Fin r) < a := by change 0 < a.1; omega
    have hle := w.2.2.2.1 ⟨0, by omega⟩ a hlt
    rw [h0] at hle
    exact abs_nonpos_iff.mp hle

private lemma alcove_eq_spin_of_one {r k : ℕ} (hr : 4 ≤ r) (w : soEvenAlcove r k)
    (h1 : w.1 ⟨0, by omega⟩ = 1) :
    soEvenAlcoveToWt w =
        (spinPosRep r (by omega)).wt (spinPosRep r (by omega)).pMax ∨
      soEvenAlcoveToWt w =
        (spinNegRep r (by omega)).wt (spinNegRep r (by omega)).pMax := by
  have hall_lt : ∀ a : Fin r, a.1 < r - 1 → w.1 a = 1 := by
    intro a ha
    have hnn := alcove_coord_nonneg hr w a ha
    have hpar := w.2.1 a ⟨0, by omega⟩
    rw [h1] at hpar
    have hle : w.1 a ≤ 1 := by
      by_cases ha0 : a.1 = 0
      · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [haeq, h1]
      · have hlt : (⟨0, by omega⟩ : Fin r) < a := by change 0 < a.1; omega
        have habs := w.2.2.2.1 ⟨0, by omega⟩ a hlt
        rw [h1] at habs
        exact le_trans (le_abs_self _) habs
    omega
  have hlast_abs : |w.1 ⟨r - 1, by omega⟩| ≤ 1 := by
    have hlt : (⟨0, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ := by change 0 < r - 1; omega
    have habs := w.2.2.2.1 ⟨0, by omega⟩ ⟨r - 1, by omega⟩ hlt
    rwa [h1] at habs
  have hlast_par := w.2.1 ⟨r - 1, by omega⟩ ⟨0, by omega⟩
  rw [h1] at hlast_par
  have hlast_cases : w.1 ⟨r - 1, by omega⟩ = 1 ∨ w.1 ⟨r - 1, by omega⟩ = -1 := by
    rcases abs_le.mp hlast_abs with ⟨hlo, hhi⟩
    omega
  rcases hlast_cases with hpos | hneg
  · left
    apply Subtype.ext; funext a
    change w.1 a = if (false && decide (a.1 = r - 1)) then -1 else 1
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hal := a.2
    by_cases ha : a.1 < r - 1
    · exact hall_lt a ha
    · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [haeq, hpos]
  · right
    apply Subtype.ext; funext a
    change w.1 a = if (true && decide (a.1 = r - 1)) then -1 else 1
    simp only [Bool.true_and, decide_eq_true_eq]
    have hal := a.2
    by_cases ha : a.1 = r - 1
    · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext ha
      simp only [ha, ↓reduceIte]
      rw [haeq, hneg]
    · simp only [ha, ↓reduceIte]
      exact hall_lt a (by omega)

private lemma alcove_step_down_vec {r k : ℕ} (hr : 4 ≤ r) (w : soEvenAlcove r k)
    (h2 : 2 ≤ w.1 ⟨0, by omega⟩) :
    ∃ (w' : soEvenAlcove r k) (p : (vecRep r (by omega)).idx),
      alcoveWtNorm w' < alcoveWtNorm w ∧
      soEvenAlcoveToWt w' + (vecRep r (by omega)).wt p = soEvenAlcoveToWt w := by
  classical
  let M : ℤ := w.1 ⟨0, by omega⟩
  by_cases hlast : w.1 ⟨r - 1, by omega⟩ = -M
  · let f : Fin r → ℤ := fun a ↦ if a.1 = r - 1 then w.1 a + 2 else w.1 a
    have hf_alc : IsSoEvenAlcove r k f := by
      refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_, fun h1 ↦ ?_⟩
      · dsimp only [f]
        have hp := w.2.1 a b
        split_ifs <;> omega
      · dsimp only [f]
        have ha := w.2.2.1 a
        split_ifs with h
        · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext h
          rw [haeq, hlast]
          have h0 := w.2.2.1 ⟨0, by omega⟩
          rw [abs_of_nonneg (by omega : 0 ≤ M)] at h0
          rw [abs_of_nonpos (by omega : -M + 2 ≤ 0)]
          omega
        · exact ha
      · dsimp only [f]
        have ha_ne : a.1 ≠ r - 1 := by
          have : a.1 < b.1 := hab; have := b.2; omega
        simp only [ha_ne, ↓reduceIte]
        split_ifs with hb
        · have hbeq : b = ⟨r - 1, by omega⟩ := Fin.ext hb
          have hlt : a < ⟨r - 1, by omega⟩ := by change a.1 < r - 1; have := a.2; omega
          have hle := w.2.2.2.1 a ⟨r - 1, by omega⟩ hlt
          rw [hlast, abs_neg, abs_of_nonneg (by omega : 0 ≤ M)] at hle
          rw [hbeq, hlast, abs_of_nonpos (by omega : -M + 2 ≤ 0)]
          omega
        · exact w.2.2.2.1 a b hab
      · dsimp only [f]
        have h0ne : (0 : ℕ) ≠ r - 1 := by omega
        have h1ne : (1 : ℕ) ≠ r - 1 := by omega
        simp only [h0ne, h1ne, ↓reduceIte]
        exact w.2.2.2.2 h1
    refine ⟨⟨f, hf_alc⟩, Sum.inr ⟨r - 1, by omega⟩, ?_, ?_⟩
    · refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      · dsimp only [f]
        split_ifs with h
        · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext h
          rw [haeq, hlast]; omega
        · exact le_rfl
      · dsimp only [f]
        simp only [↓reduceIte, hlast]; omega
    · apply Subtype.ext; funext a
      change f a + (if a = ⟨r - 1, by omega⟩ then (-2 : ℤ) else 0) = w.1 a
      dsimp only [f]
      by_cases ha : a.1 = r - 1
      · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext ha
        simp only [haeq, ↓reduceIte]; ring
      · have hane : a ≠ ⟨r - 1, by omega⟩ := fun h ↦ ha (congrArg Fin.val h)
        simp only [ha, hane, ↓reduceIte, add_zero]
  · let S : Finset (Fin r) := Finset.univ.filter (fun a : Fin r ↦ w.1 a = M)
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let a₀ : Fin r := S.max' hSne
    have ha₀_eq : w.1 a₀ = M := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hlt_a₀ : ∀ a : Fin r, a < a₀ → w.1 a = M := by
      intro a ha
      have hle1 := w.2.2.2.1 a a₀ ha
      rw [ha₀_eq, abs_of_nonneg (by omega : 0 ≤ M)] at hle1
      have hle2 : w.1 a ≤ M := by
        by_cases ha0 : a.1 = 0
        · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [haeq]
        · have h0a : (⟨0, by omega⟩ : Fin r) < a := by change 0 < a.1; omega
          have h0le := w.2.2.2.1 ⟨0, by omega⟩ a h0a
          exact le_trans (le_abs_self _) h0le
      omega
    have hgt_a₀ : ∀ b : Fin r, a₀ < b → |w.1 b| ≤ M - 2 := by
      intro b hb
      have hneM : w.1 b ≠ M := by
        intro heq
        have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hle := S.le_max' b hbS
        exact not_le.mpr hb hle
      have habs : |w.1 b| ≤ M := by
        have hle := w.2.2.2.1 a₀ b hb
        rwa [ha₀_eq] at hle
      have hpar := w.2.1 b ⟨0, by omega⟩
      have hblt := b.2
      by_cases hbl : b.1 < r - 1
      · have hnn := alcove_coord_nonneg hr w b hbl
        rw [abs_of_nonneg hnn] at habs ⊢
        omega
      · have hbeq : b = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hneNegM : w.1 b ≠ -M := by rwa [hbeq]
        rcases abs_le.mp habs with ⟨hlo, hhi⟩
        rw [abs_le]
        omega
    let f : Fin r → ℤ := fun a ↦ if a = a₀ then w.1 a - 2 else w.1 a
    have hf_alc : IsSoEvenAlcove r k f := by
      refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_, fun h1 ↦ ?_⟩
      · dsimp only [f]
        have hp := w.2.1 a b
        split_ifs <;> omega
      · dsimp only [f]
        have ha := w.2.2.1 a
        split_ifs with h
        · subst h
          rw [ha₀_eq] at ha ⊢
          rw [abs_of_nonneg (by omega : 0 ≤ M)] at ha
          rw [abs_of_nonneg (by omega : 0 ≤ M - 2)]
          omega
        · exact ha
      · dsimp only [f]
        by_cases ha : a = a₀
        · subst ha
          have hbne : b ≠ a₀ := ne_of_gt hab
          simp only [↓reduceIte, hbne, ha₀_eq]
          exact hgt_a₀ b hab
        · by_cases hb : b = a₀
          · subst hb
            simp only [ha, ↓reduceIte, hlt_a₀ a hab, ha₀_eq]
            rw [abs_of_nonneg (by omega : 0 ≤ M - 2)]
            omega
          · simp only [ha, hb, ↓reduceIte]
            exact w.2.2.2.1 a b hab
      · dsimp only [f]
        have hle : ∀ a : Fin r, f a ≤ w.1 a := fun a ↦ by
          dsimp only [f]; split_ifs <;> omega
        linarith [hle ⟨0, by omega⟩, hle ⟨1, h1⟩, w.2.2.2.2 h1]
    refine ⟨⟨f, hf_alc⟩, Sum.inl a₀, ?_, ?_⟩
    · refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ _, ?_⟩
      · dsimp only [f]
        split_ifs with h
        · subst h; rw [ha₀_eq]; omega
        · exact le_rfl
      · dsimp only [f]
        simp only [↓reduceIte, ha₀_eq]; omega
    · apply Subtype.ext; funext a
      change f a + (if a = a₀ then (2 : ℤ) else 0) = w.1 a
      dsimp only [f]
      split_ifs <;> ring

/-- Every integrable level-$k$ weight $w \in P_+^k(\mathfrak{so}_{2r})$ ($r \ge 4$, $k \ge 1$) is
realized by a `WordIdemFamily` on `Set.Ioc 0 (1 / soEvenModulus r k)` inside a word of the form
`List.replicate m (vecRep r _) ++ tail` with `tail = []` or `tail = [spinRep r _ s]`. -/
theorem exists_alcoveFamily_gen (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (w : soEvenAlcove r k) :
    ∃ (m : ℕ) (tail : List (MinusculeRep r)),
      (tail = [] ∨ ∃ s : Bool, tail = [spinRep r (by omega) s]) ∧
      Nonempty (WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
        (List.replicate m (vecRep r (by omega)) ++ tail)
        (soEvenAlcoveToWt w) (soEvenAlcove_dominant (by omega) w)) := by
  suffices h : ∀ n : ℕ, ∀ w : soEvenAlcove r k, alcoveWtNorm w ≤ n →
      ∃ (m : ℕ) (tail : List (MinusculeRep r)),
        (tail = [] ∨ ∃ s : Bool, tail = [spinRep r (by omega) s]) ∧
        Nonempty (WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
          (List.replicate m (vecRep r (by omega)) ++ tail)
          (soEvenAlcoveToWt w) (soEvenAlcove_dominant (by omega) w)) from
    h (alcoveWtNorm w) w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    have h0 : w.1 ⟨0, by omega⟩ = 0 := by
      have hle : (w.1 ⟨0, by omega⟩).natAbs ≤ alcoveWtNorm w :=
        Finset.single_le_sum (f := fun a : Fin r ↦ (w.1 a).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin r))
      omega
    have hw0 : w = soEvenUnit r k := alcove_eq_unit_of_zero hr w h0
    subst hw0
    have heq : (0 : SoEvenWt r) = soEvenAlcoveToWt (soEvenUnit r k) :=
      (Subtype.ext (soEvenUnit_val r k)).symm
    exact ⟨0, [], Or.inl rfl, ⟨(unitFamily hr (soEvenModulus_inv_lt_one (k := k) hr)).congrWt
      (soEvenAlcove_dominant (by omega) (soEvenUnit r k)) heq⟩⟩
  | succ n ih =>
    intro w hw
    have hnn : 0 ≤ w.1 ⟨0, by omega⟩ :=
      alcove_coord_nonneg hr w ⟨0, by omega⟩ (by dsimp; omega)
    by_cases h0 : w.1 ⟨0, by omega⟩ = 0
    · have hw0 : w = soEvenUnit r k := alcove_eq_unit_of_zero hr w h0
      subst hw0
      have heq : (0 : SoEvenWt r) = soEvenAlcoveToWt (soEvenUnit r k) :=
        (Subtype.ext (soEvenUnit_val r k)).symm
      exact ⟨0, [], Or.inl rfl, ⟨(unitFamily hr (soEvenModulus_inv_lt_one (k := k) hr)).congrWt
        (soEvenAlcove_dominant (by omega) (soEvenUnit r k)) heq⟩⟩
    · by_cases h1 : w.1 ⟨0, by omega⟩ = 1
      · rcases alcove_eq_spin_of_one hr w h1 with hpos | hneg
        · exact ⟨0, [spinPosRep r (by omega)], Or.inr ⟨false, rfl⟩,
            ⟨(minFamily hr (soEvenModulus_inv_lt_one (k := k) hr)
              (spinPosRep r (by omega))).congrWt
              (soEvenAlcove_dominant (by omega) w) hpos.symm⟩⟩
        · exact ⟨0, [spinNegRep r (by omega)], Or.inr ⟨true, rfl⟩,
            ⟨(minFamily hr (soEvenModulus_inv_lt_one (k := k) hr)
              (spinNegRep r (by omega))).congrWt
              (soEvenAlcove_dominant (by omega) w) hneg.symm⟩⟩
      · have h2 : 2 ≤ w.1 ⟨0, by omega⟩ := by omega
        obtain ⟨w', p, hlt, hstep⟩ := alcove_step_down_vec hr w h2
        obtain ⟨m', tail, htail, ⟨F'⟩⟩ := ih w' (by omega)
        obtain ⟨fam, _, _⟩ := pieriSplit_vec hr hk w' F'
        have hmem : soEvenAlcoveToWt w ∈ pieriSet r (soEvenAlcoveToWt w') (vecRep r (by omega)) :=
          mem_pieriSet_iff.mpr ⟨soEvenAlcove_dominant (by omega) w, p, hstep⟩
        exact ⟨m' + 1, tail, htail, ⟨(fam (soEvenAlcoveToWt w) hmem).congrWord rfl⟩⟩

/-- Every integrable level-$k$ weight $w \in P_+^k(\mathfrak{so}_{2r})$ ($r \ge 4$, $k \ge 1$) is
realized by a `WordIdemFamily` on `Set.Ioc 0 (1 / soEvenModulus r k)`. -/
theorem exists_alcoveFamily (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (w : soEvenAlcove r k) :
    ∃ L : List (MinusculeRep r),
      Nonempty (WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L
        (soEvenAlcoveToWt w) (soEvenAlcove_dominant (by omega) w)) := by
  obtain ⟨m, tail, _, hF⟩ := exists_alcoveFamily_gen r k hr hk w
  exact ⟨List.replicate m (vecRep r (by omega)) ++ tail, hF⟩

/-- Canonical minuscule word chosen for each alcove weight `w : soEvenAlcove r k`, with the unit
weight `soEvenUnit r k` assigned the empty word `[]`. -/
noncomputable def alcoveWord (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (w : soEvenAlcove r k) :
    List (MinusculeRep r) :=
  if w = soEvenUnit r k then [] else (exists_alcoveFamily r k hr hk w).choose

/-- Canonical `WordIdemFamily` realizing each alcove weight `w : soEvenAlcove r k` across
`Set.Ioc 0 (1 / soEvenModulus r k)`. -/
noncomputable def alcoveFamily (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (w : soEvenAlcove r k) :
    WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
      (alcoveWord r k hr hk w) (soEvenAlcoveToWt w) (soEvenAlcove_dominant (by omega) w) :=
  if h : w = soEvenUnit r k then
    have hW : ([] : List (MinusculeRep r)) = alcoveWord r k hr hk w := by simp [alcoveWord, h]
    have hwt : (0 : SoEvenWt r) = soEvenAlcoveToWt w := by
      rw [h]; exact (Subtype.ext (soEvenUnit_val r k)).symm
    ((unitFamily hr (soEvenModulus_inv_lt_one (k := k) hr)).congrWt
      (soEvenAlcove_dominant (by omega) w) hwt).congrWord hW
  else
    have hW : (exists_alcoveFamily r k hr hk w).choose = alcoveWord r k hr hk w := by
      simp [alcoveWord, h]
    (Classical.choice (exists_alcoveFamily r k hr hk w).choose_spec).congrWord hW

@[simp]
lemma alcoveWord_unit (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    alcoveWord r k hr hk (soEvenUnit r k) = [] := by
  simp [alcoveWord]

/-! ### Section 4: Categorical Partial-Trace Cyclicity and Rational Double-Braiding Action -/

/-- Left-slot naturality/conjugation for `SoEvenMod.rightPartialTrace`. -/
lemma rightPartialTrace_conj_left {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X X' Y : SoEvenMod r hr t ht}
    (g : X' ⟶ X) (f : X ⊗ Y ⟶ X ⊗ Y) (h : X ⟶ X') :
    SoEvenMod.rightPartialTrace ((g ▷ Y) ≫ f ≫ (h ▷ Y)) =
      g ≫ SoEvenMod.rightPartialTrace f ≫ h := by
  let evY : Y ⊗ Yᘁ ⟶ 𝟙_ (SoEvenMod r hr t ht) :=
    (TauCeti.pivotalIsoApp Y).hom ▷ Yᘁ ≫ ε_ Yᘁ Yᘁᘁ
  change (ρ_ X').inv ≫ X' ◁ η_ Y Yᘁ ≫ (α_ X' Y Yᘁ).inv ≫ ((g ▷ Y) ≫ f ≫ (h ▷ Y)) ▷ Yᘁ ≫
      (α_ X' Y Yᘁ).hom ≫ X' ◁ evY ≫ (ρ_ X').hom =
    g ≫ ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ f ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫
      X ◁ evY ≫ (ρ_ X).hom) ≫ h
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc g Y Yᘁ,
    whisker_exchange_assoc g (η_ Y Yᘁ),
    ← rightUnitor_inv_naturality_assoc g,
    associator_naturality_left_assoc h Y Yᘁ,
    ← whisker_exchange_assoc h evY,
    rightUnitor_naturality h]

/-- Right-slot cyclicity for `SoEvenMod.rightPartialTrace`. -/
lemma rightPartialTrace_slide_right {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z : SoEvenMod r hr t ht} (a : Y ⟶ Z) (f : X ⊗ Z ⟶ X ⊗ Y) :
    SoEvenMod.rightPartialTrace ((X ◁ a) ≫ f) =
      SoEvenMod.rightPartialTrace (f ≫ (X ◁ a)) := by
  let evY : Y ⊗ Yᘁ ⟶ 𝟙_ (SoEvenMod r hr t ht) :=
    (TauCeti.pivotalIsoApp Y).hom ▷ Yᘁ ≫ ε_ Yᘁ Yᘁᘁ
  let evZ : Z ⊗ Zᘁ ⟶ 𝟙_ (SoEvenMod r hr t ht) :=
    (TauCeti.pivotalIsoApp Z).hom ▷ Zᘁ ≫ ε_ Zᘁ Zᘁᘁ
  have hev : Y ◁ (aᘁ) ≫ evY = a ▷ Zᘁ ≫ evZ := by
    dsimp only [evY, evZ]
    rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation (aᘁ),
      ← comp_whiskerRight_assoc, ← TauCeti.pivotalIsoApp_hom_naturality a,
      comp_whiskerRight_assoc]
  have hcoev : η_ Y Yᘁ ≫ a ▷ Yᘁ = η_ Z Zᘁ ≫ Z ◁ (aᘁ) :=
    (coevaluation_comp_rightAdjointMate a).symm
  change (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ ((X ◁ a) ≫ f) ▷ Yᘁ ≫
      (α_ X Y Yᘁ).hom ≫ X ◁ evY ≫ (ρ_ X).hom =
    (ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv ≫ (f ≫ (X ◁ a)) ▷ Zᘁ ≫
      (α_ X Z Zᘁ).hom ≫ X ◁ evZ ≫ (ρ_ X).hom
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  rw [← associator_inv_naturality_middle_assoc X a Yᘁ,
    ← MonoidalCategory.whiskerLeft_comp_assoc X (η_ Y Yᘁ) (a ▷ Yᘁ), hcoev,
    MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc X Z (aᘁ),
    whisker_exchange_assoc f (aᘁ),
    associator_naturality_right_assoc X Y (aᘁ),
    ← MonoidalCategory.whiskerLeft_comp_assoc X (Y ◁ aᘁ) evY, hev,
    MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc X a Zᘁ]

/-- Retract invariance in the right slot of `SoEvenMod.rightPartialTrace`. -/
lemma rightPartialTrace_retract_right {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y M : SoEvenMod r hr t ht} (i : M ⟶ Y) (ret : Y ⟶ M) (hir : i ≫ ret = 𝟙 M)
    (f : X ⊗ M ⟶ X ⊗ M) :
    SoEvenMod.rightPartialTrace ((X ◁ ret) ≫ f ≫ (X ◁ i)) =
      SoEvenMod.rightPartialTrace f := by
  rw [← Category.assoc, ← rightPartialTrace_slide_right i ((X ◁ ret) ≫ f),
    ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hir,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Rational double-braiding right partial trace**: for any two `WordIdemFamily`s `F₁, F₂` on
`S = Set.Ioc 0 b` ($0 < b < 1$), at every `t ∈ S` the right partial trace of the double braiding
`β_{M₂, M₁} ≫ β_{M₁, M₂}` acts on `M₂ = F₂.toMod` by the classical character of `w₁` evaluated at
`2 w₂ + 4ρ`. -/
theorem WordIdemFamily.centralAction_eq_smul {r : ℕ} {hr : 4 ≤ r} {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1)
    {L₁ L₂ : List (MinusculeRep r)} {w₁ w₂ : SoEvenWt r}
    {hw₁ : soEvenDominant r w₁} {hw₂ : soEvenDominant r w₂}
    (F₁ : WordIdemFamily hr (Set.Ioc 0 b) L₁ w₁ hw₁)
    (F₂ : WordIdemFamily hr (Set.Ioc 0 b) L₂ w₂ hw₂)
    {t : ℝ} (htS : t ∈ Set.Ioc 0 b) (ht : qDiff t ≠ 0) :
    SoEvenMod.rightPartialTrace
        ((β_ (F₂.toMod htS ht) (F₁.toMod htS ht)).hom ≫
          (β_ (F₁.toMod htS ht) (F₂.toMod htS ht)).hom) =
      (∑ μ ∈ Finset.univ.image (tensorWordWt L₁),
          (classicalChar r hr w₁ hw₁ μ : ℂ) *
            qZeta t ^ soEvenInner4 μ.1 (2 • w₂ + soEvenFourRho r).1) •
        𝟙 (F₂.toMod htS ht) := by
  let S : Set ℝ := Set.Ioc 0 b
  let val : ℝ → ℂ := fun s ↦
    ∑ μ ∈ Finset.univ.image (tensorWordWt L₁),
      (classicalChar r hr w₁ hw₁ μ : ℂ) *
        qZeta s ^ soEvenInner4 μ.1 (2 • w₂ + soEvenFourRho r).1
  let C : ℝ → (TensorWordIdx L₂ → ℂ) →ₗ[ℂ] (TensorWordIdx L₂ → ℂ) := fun s ↦
    rightPartialTracePiExt L₂ L₁ s
      ((braidingWordExt L₁ L₂ s ∘ₗ braidingWordExt L₂ L₁ s) ∘ₗ
        kroneckerMap (F₂.proj s) (F₁.proj s))
  have hC_rat : IsRationalPiFamily S C :=
    isRationalPiFamily_rightPartialTracePiExt L₂ L₁
      (isRationalPiFamily_comp
        ((isLaurentPiFamily_comp (isLaurentPiFamily_braidingWordExt L₁ L₂)
          (isLaurentPiFamily_braidingWordExt L₂ L₁)).toRational S)
        (isRationalPiFamily_kronecker F₂.isRational F₁.isRational))
  have hval_rat : IsRationalQZeta S val :=
    (isLaurentQZeta_sum _ _ fun μ _ ↦
      (isLaurentQZeta_const _).mul (isLaurentQZeta_qZeta_zpow _)).toRational S
  have hR_rat : IsRationalPiFamily S (fun s ↦ val s • F₂.proj s) :=
    isRationalPiFamily_smul hval_rat F₂.isRational
  have hC_eq_map : ∀ s (hsS : s ∈ S) (hs : qDiff s ≠ 0),
      C s = toWordMap (F₂.retr hsS hs ≫
        SoEvenMod.rightPartialTrace
          ((β_ (F₂.toMod hsS hs) (F₁.toMod hsS hs)).hom ≫
            (β_ (F₁.toMod hsS hs) (F₂.toMod hsS hs)).hom) ≫
        F₂.incl hsS hs) := by
    intro s hsS hs
    let X := tensorWordMod (by omega) s hs L₂
    let Y := tensorWordMod (by omega) s hs L₁
    let M₂ := F₂.toMod hsS hs
    let M₁ := F₁.toMod hsS hs
    let i₂ := F₂.incl hsS hs
    let r₂ := F₂.retr hsS hs
    let i₁ := F₁.incl hsS hs
    let r₁ := F₁.retr hsS hs
    let D : X ⊗ Y ⟶ X ⊗ Y := (β_ X Y).hom ≫ (β_ Y X).hom
    let DM : M₂ ⊗ M₁ ⟶ M₂ ⊗ M₁ := (β_ M₂ M₁).hom ≫ (β_ M₁ M₂).hom
    have hnat : (F₂.toEndHom hsS hs ⊗ₘ F₁.toEndHom hsS hs) ≫ D =
        (r₂ ▷ Y) ≫ ((M₂ ◁ r₁) ≫ DM ≫ (M₂ ◁ i₁)) ≫ (i₂ ▷ Y) := by
      have hcomm : DM ≫ (i₂ ⊗ₘ i₁) = (i₂ ⊗ₘ i₁) ≫ D := by
        dsimp only [DM, D]
        rw [Category.assoc, ← braiding_naturality, ← Category.assoc, ← braiding_naturality,
          Category.assoc]
      calc (F₂.toEndHom hsS hs ⊗ₘ F₁.toEndHom hsS hs) ≫ D
          = ((r₂ ≫ i₂) ⊗ₘ (r₁ ≫ i₁)) ≫ D := by rw [F₂.retr_comp_incl, F₁.retr_comp_incl]
        _ = (r₂ ⊗ₘ r₁) ≫ ((i₂ ⊗ₘ i₁) ≫ D) := by rw [← tensorHom_comp_tensorHom, Category.assoc]
        _ = (r₂ ⊗ₘ r₁) ≫ (DM ≫ (i₂ ⊗ₘ i₁)) := by rw [← hcomm]
        _ = (r₂ ▷ Y) ≫ ((M₂ ◁ r₁) ≫ DM ≫ (M₂ ◁ i₁)) ≫ (i₂ ▷ Y) := by
          rw [tensorHom_def, tensorHom_def']
          simp only [Category.assoc]
          rfl
    have hptr : SoEvenMod.rightPartialTrace ((F₂.toEndHom hsS hs ⊗ₘ F₁.toEndHom hsS hs) ≫ D) =
        r₂ ≫ SoEvenMod.rightPartialTrace DM ≫ i₂ := by
      rw [hnat,
        rightPartialTrace_conj_left r₂ ((M₂ ◁ r₁) ≫ DM ≫ (M₂ ◁ i₁)) i₂,
        rightPartialTrace_retract_right i₁ r₁ (F₁.incl_comp_retr hsS hs) DM]
    dsimp only [C]
    rw [← F₂.toWordMap_toEndHom hsS hs, ← F₁.toWordMap_toEndHom hsS hs,
      ← toWordPairMap_tensorHom, braidingWordExt_eq_braiding L₁ L₂ (by omega) s hs,
      braidingWordExt_eq_braiding L₂ L₁ (by omega) s hs,
      ← toWordPairMap_comp, ← toWordPairMap_comp, rightPartialTracePiExt_eq, hptr]
  let b₂ := SoEvenMod.wtSuppSmallTBound (Finset.univ.image (tensorWordWt L₂))
  let δ : ℝ := min b b₂
  have hδ_pos : 0 < δ := lt_min hb0 (SoEvenMod.wtSuppSmallTBound_pos _)
  have hδ_sub : Set.Ioo 0 δ ⊆ S := fun s hs ↦ ⟨hs.1, le_trans hs.2.le (min_le_left _ _)⟩
  have hsmall : ∀ s ∈ Set.Ioo 0 δ, C s = val s • F₂.proj s := by
    intro s hs_ioo
    have hsS : s ∈ S := hδ_sub hs_ioo
    have hs : qDiff s ≠ 0 := qDiff_ne_zero_of_Ioo hsS.1 (lt_of_le_of_lt hsS.2 hb1)
    have hsm : s < SoEvenMod.wtSuppSmallTBound (tensorWordMod (by omega) s hs L₂).wtSupp := by
      rw [tensorWordMod_wtSupp]
      exact lt_of_lt_of_le hs_ioo.2 (min_le_right _ _)
    let M₂ := F₂.toMod hsS hs
    let M₁ := F₁.toMod hsS hs
    have hsimp : SoEvenMod.IsSimpleSoEvenMod M₂ := F₂.isSimple_small_t hsS hsS.1 hs hsm
    obtain ⟨w₀, x₀, _, hx₀_ne, hx₀_wt, hx₀_E, _, hx₀_le, _⟩ := hsimp.exists_unique_hw
    have hw₀_eq : w₀ = w₂ := by
      have hfin2 : Module.finrank ℂ (LinearMap.range (M₂.wtProj w₂)) = 1 := by
        rw [F₂.wtSpace_finrank_toMod hsS hs w₂, classicalChar_self hr w₂ hw₂]
      have hne2 : LinearMap.range (M₂.wtProj w₂) ≠ ⊥ := fun hb ↦ by
        rw [hb, finrank_bot] at hfin2; omega
      obtain ⟨y, ⟨z, rfl⟩, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
      have hy_wt : M₂.wtProj w₂ (M₂.wtProj w₂ z) = M₂.wtProj w₂ z :=
        congrArg (fun g : _ →ₗ[ℂ] _ ↦ g z) (M₂.wtProj_idem w₂)
      obtain ⟨c₁, hc₁⟩ := hx₀_le w₂ _ hy_wt hy_ne
      have hfin0 : Module.finrank ℂ (LinearMap.range (M₂.wtProj w₀)) ≠ 0 := by
        intro h0
        have hbot : LinearMap.range (M₂.wtProj w₀) = ⊥ := Submodule.finrank_eq_zero.mp h0
        have hmem : x₀ ∈ LinearMap.range (M₂.wtProj w₀) := ⟨x₀, hx₀_wt⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hx₀_ne hmem
      rw [F₂.wtSpace_finrank_toMod hsS hs w₀] at hfin0
      have hht_le := (classicalChar_ht_le hr hw₂ hfin0).1
      have hht_ge : soEvenInner4 w₂.1 (soEvenFourRho r).1 ≤
          soEvenInner4 w₀.1 (soEvenFourRho r).1 := by
        have hsub_eq : w₀ - w₂ = degWt r c₁ := by rw [hc₁]; abel
        have hdiff : soEvenInner4 (w₀ - w₂).1 (soEvenFourRho r).1 =
            8 * ∑ i : Fin r, (c₁ i : ℤ) := by
          rw [hsub_eq]
          change soEvenInner4 (∑ i : Fin r, (c₁ i : ℤ) • soEvenSimpleRoot r i).1
            (soEvenFourRho r).1 = 8 * ∑ i : Fin r, (c₁ i : ℤ)
          have hlin : ∀ A : Finset (Fin r),
              soEvenInner4 (∑ i ∈ A, (c₁ i : ℤ) • soEvenSimpleRoot r i).1 (soEvenFourRho r).1 =
                ∑ i ∈ A, 8 * (c₁ i : ℤ) := by
            intro A
            induction A using Finset.induction_on with
            | empty => simp
            | insert a A ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add,
                soEvenInner4_add_left, ih]
              congr 1
              change soEvenInner4 ((c₁ a : ℤ) • (soEvenSimpleRoot r a).1) (soEvenFourRho r).1 = _
              rw [soEvenInner4_smul_left, soEvenInner4_comm,
                soEvenInner4_simpleRoot (by omega : 2 ≤ r),
                soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
              ring
          rw [hlin, ← Finset.mul_sum]
        have hsub : soEvenInner4 (w₀ - w₂).1 (soEvenFourRho r).1 =
            soEvenInner4 w₀.1 (soEvenFourRho r).1 - soEvenInner4 w₂.1 (soEvenFourRho r).1 := by
          rw [sub_eq_add_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg, soEvenInner4_add_left,
            soEvenInner4_neg_left, sub_eq_add_neg]
        have hsum_nn : 0 ≤ ∑ i : Fin r, (c₁ i : ℤ) :=
          Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
        omega
      exact (classicalChar_ht_le hr hw₂ hfin0).2 (le_antisymm hht_le hht_ge)
    rw [hw₀_eq] at hx₀_wt
    let cOp : M₂ ⟶ M₂ :=
      SoEvenMod.rightPartialTrace ((β_ M₂ M₁).hom ≫ (β_ M₁ M₂).hom)
    obtain ⟨c, hc⟩ := hsimp.end_eq_smul cOp
    have hhw := SoEvenMod.wtProj_rightPartialTrace_doubleBraiding_hw (X := M₂) (Y := M₁)
      hx₀_wt hx₀_E
    have htr : LinearMap.trace ℂ M₁.carrier
          (M₁.wtDiag (fun u ↦ qZeta s ^ soEvenInner4 u.1 (2 • w₂ + soEvenFourRho r).1)) =
        val s := by
      rw [SoEvenMod.trace_wtDiag]
      have hsupp : M₁.wtSupp = Finset.univ.image (tensorWordWt L₁) := by
        change (F₁.toSubmod hsS hs).toSubMod.wtSupp = _
        rw [SoEvenMod.SoEvenSubmod.toSubMod_wtSupp, tensorWordMod_wtSupp]
      rw [hsupp]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [F₁.wtSpace_finrank_toMod hsS hs μ, mul_comm]
    rw [htr] at hhw
    have hc_apply : M₂.wtProj w₂ (cOp.toLinearMap x₀) = c • x₀ := by
      rw [hc]
      change M₂.wtProj w₂ (c • x₀) = c • x₀
      rw [map_smul, hx₀_wt]
    rw [hc_apply] at hhw
    have hceq : c = val s := smul_left_injective ℂ hx₀_ne hhw
    rw [hC_eq_map s hsS hs]
    change toWordMap (F₂.retr hsS hs ≫ cOp ≫ F₂.incl hsS hs) = _
    rw [hc, hceq, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      F₂.retr_comp_incl, toWordMap_smul, F₂.toWordMap_toEndHom]
  have hall := isRationalPiFamily_eq_of_eq_on_Ioo hC_rat hR_rat hδ_pos hδ_sub hsmall t htS
  rw [hC_eq_map t htS ht, ← F₂.toWordMap_toEndHom htS ht, ← toWordMap_smul] at hall
  have hend : F₂.retr htS ht ≫
        SoEvenMod.rightPartialTrace
          ((β_ (F₂.toMod htS ht) (F₁.toMod htS ht)).hom ≫
            (β_ (F₁.toMod htS ht) (F₂.toMod htS ht)).hom) ≫
        F₂.incl htS ht =
      val t • F₂.toEndHom htS ht :=
    toWordMap_injective hall
  calc SoEvenMod.rightPartialTrace
          ((β_ (F₂.toMod htS ht) (F₁.toMod htS ht)).hom ≫
            (β_ (F₁.toMod htS ht) (F₂.toMod htS ht)).hom)
      = F₂.incl htS ht ≫
          (F₂.retr htS ht ≫
            SoEvenMod.rightPartialTrace
              ((β_ (F₂.toMod htS ht) (F₁.toMod htS ht)).hom ≫
                (β_ (F₁.toMod htS ht) (F₂.toMod htS ht)).hom) ≫
            F₂.incl htS ht) ≫
          F₂.retr htS ht := by
        simp only [Category.assoc, F₂.incl_comp_retr, Category.comp_id]
        rw [← Category.assoc, F₂.incl_comp_retr, Category.id_comp]
    _ = F₂.incl htS ht ≫ (val t • F₂.toEndHom htS ht) ≫ F₂.retr htS ht := by rw [hend]
    _ = val t • 𝟙 (F₂.toMod htS ht) := by
        rw [← F₂.retr_comp_incl htS ht, Linear.smul_comp, Linear.comp_smul,
          Category.assoc, F₂.incl_comp_retr, Category.comp_id, F₂.incl_comp_retr]

/-! ### Section 5: Quantum Dimensions, Wall Vanishing, Twists, and Hopf Links at $t = 1/m$ -/

/-- At $t = 1/(k + 2r - 2)$, the right quantum dimension of `alcoveFamily v` equals the positive
real Kac--Peterson normalized $S$-matrix entry `soEvenSMatrix r k (soEvenUnit r k) v`. -/
theorem alcoveFamily_rightDim {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenMod.unitScalar
        (TauCeti.rightDim ((alcoveFamily r k hr hk v).toMod
          (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr))) =
      soEvenSMatrix r k (soEvenUnit r k) v := by
  rw [(alcoveFamily r k hr hk v).rightDim_eq]
  exact classicalChar_qdim_alcove_eq_sMatrix hr v _
    (fun μ hμ ↦ (alcoveFamily r k hr hk v).wtSupp_covers (soEvenModulus_inv_mem hr) hμ)

/-- At $t = 1/(k + 2r - 2)$, any `WordIdemFamily` whose highest weight lies on the affine wall
`ν₀ + ν₁ = 2k + 2` has right quantum dimension zero. -/
theorem wallFamily_rightDim {r k : ℕ} (hr : 4 ≤ r) {L : List (MinusculeRep r)}
    {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν)
    (hwall : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ = 2 * (k : ℤ) + 2) :
    SoEvenMod.unitScalar
        (TauCeti.rightDim (F.toMod
          (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr))) = 0 := by
  rw [F.rightDim_eq]
  exact classicalChar_qdim_wall_eq_zero hr ν hν hwall _
    (fun μ hμ ↦ F.wtSupp_covers (soEvenModulus_inv_mem hr) hμ)

/-- At $t = 1/(k + 2r - 2)$, the categorical Hopf link of `alcoveFamily v₁` and `alcoveFamily v₂`
equals `star (soEvenSMatrix r k v₁ v₂)`. -/
theorem alcoveFamily_hopfLink {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v₁ v₂ : soEvenAlcove r k) :
    let htS := soEvenModulus_inv_mem (k := k) hr
    let ht := qDiff_soEvenModulus_inv_ne_zero (k := k) hr
    let M₁ := (alcoveFamily r k hr hk v₁).toMod htS ht
    let M₂ := (alcoveFamily r k hr hk v₂).toMod htS ht
    SoEvenMod.unitScalar (TauCeti.rightTrace ((β_ M₁ M₂).hom ≫ (β_ M₂ M₁).hom)) =
      star (soEvenSMatrix r k v₁ v₂) := by
  intro htS ht M₁ M₂
  have hsymm : TauCeti.rightTrace ((β_ M₁ M₂).hom ≫ (β_ M₂ M₁).hom) =
      TauCeti.rightTrace ((β_ M₂ M₁).hom ≫ (β_ M₁ M₂).hom) :=
    TauCeti.rightTrace_comm (β_ M₁ M₂).hom (β_ M₂ M₁).hom
  rw [hsymm]
  have hptr := WordIdemFamily.centralAction_eq_smul
    (soEvenModulus_inv_pos hr) (soEvenModulus_inv_lt_one hr)
    (alcoveFamily r k hr hk v₁) (alcoveFamily r k hr hk v₂) htS ht
  rw [SoEvenMod.rightTrace_doubleBraiding_of_scalar_partialTrace hptr,
    alcoveFamily_rightDim hr hk v₂]
  exact classicalChar_alcove_eval_eq_sMatrix hr v₁ v₂ _
    (fun μ hμ ↦ (alcoveFamily r k hr hk v₁).wtSupp_covers htS hμ)

/-- At $t = 1/(k + 2r - 2)$, the balanced ribbon twist on `alcoveFamily v` equals
`soEvenTwist r k v • 𝟙 _`. -/
theorem alcoveFamily_twist {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    let htS := soEvenModulus_inv_mem (k := k) hr
    let ht := qDiff_soEvenModulus_inv_ne_zero (k := k) hr
    TauCeti.BalancedCategory.twist.hom.app ((alcoveFamily r k hr hk v).toMod htS ht) =
      soEvenTwist r k v • 𝟙 ((alcoveFamily r k hr hk v).toMod htS ht) := by
  intro htS ht
  rw [(alcoveFamily r k hr hk v).twist_app htS ht]
  congr 1
  have hm : (soEvenModulus r k : ℝ) = (k : ℝ) + 2 * (r : ℝ) - 2 := by
    rw [soEvenModulus_def, Nat.cast_sub (by omega)]
    push_cast; ring
  change qZeta (1 / (soEvenModulus r k : ℝ)) ^
      soEvenInner4 (soEvenAlcoveToWt v).1 (soEvenAlcoveToWt v + soEvenFourRho r).1 =
    soEvenTwist r k v
  rw [hm]
  exact SoEvenMod.qZeta_twist_eq_soEvenTwist r k v

end CategoryTheory
