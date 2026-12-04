module

public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Hyperplane


/-!
# General-Position Schmidt Subspace Theorem and Simultaneous $S$-Adic Roth–Ridout

Derives the General-Position Schmidt Subspace Theorem for arbitrary finite families of linear forms
and the number-field simultaneous $S$-adic Roth–Ridout–LeVeque approximation theorem (in both
relative- and absolute-height forms) from `NumberField.schmidt_subspace_hyperplanes`.

## Main declarations

- **`@[megatheorem_corollary]` consequences of `NumberField.schmidt_subspace_theorem`**:
  `NumberField.schmidt_subspace_generalPosition`,
  `NumberField.schmidt_subspace_generalPosition_projectivization`,
  `NumberField.finite_simultaneous_ridout`, `NumberField.finite_simultaneous_ridout_abs`.
-/

public section

open AbsoluteValue Finset Height Module NumberField Real

namespace NumberField

section PrivateHelpers

private lemma finitePlace_val_ne_infinitePlace {K : Type*} [Field K] [NumberField K]
    (u : FinitePlace K) (v : InfinitePlace K) : u.1 ≠ v.1 := fun heq ↦ by
  have h2 : u.1 (2 : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := u.1) (by simp) u.1.map_one u.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show v (2 : K) = 2 by simpa using v.map_natCast 2]

private lemma projMulHeight_eq_rep {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (p : Projectivization K (ι → K)) : Projectivization.mulHeight p = Height.mulHeight p.rep := by
  conv_lhs => rw [← p.mk_rep, Projectivization.mulHeight_mk p.rep_ne_zero]

private lemma normRatio_algebraMap_eq {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue F ℝ} (hw : w.LiesOver v)
    (φ : Module.Dual F (ι → F)) (x : ι → K) :
    LinearMap.normRatio w φ (fun j ↦ algebraMap K F (x j)) =
      w (φ fun j ↦ algebraMap K F (x j)) / (LinearMap.absNorm w φ * ⨆ j : ι, v (x j)) := by
  rw [LinearMap.normRatio_def]; congr 3; ext j; exact hw.apply_algebraMap v (x j)

private lemma mul_rpow_le_half_eps {C₀ H a ε : ℝ} (hH : 0 < H) (hε : 0 < ε)
    (hB : (max 1 C₀) ^ (2 / ε) < H) : C₀ * H ^ (-a - ε) ≤ H ^ (-a - ε / 2) := by
  have hC_pos : 0 < max 1 C₀ := zero_lt_one.trans_le (le_max_left 1 C₀)
  have hC₀_le : C₀ ≤ H ^ (ε / 2) := by
    have hr := Real.rpow_lt_rpow (by positivity : 0 ≤ (max 1 C₀) ^ (2 / ε)) hB (half_pos hε)
    rw [← Real.rpow_mul hC_pos.le, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at hr
    exact (le_max_right 1 C₀).trans hr.le
  calc C₀ * H ^ (-a - ε) ≤ H ^ (ε / 2) * H ^ (-a - ε) :=
        mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hH.le _)
    _ = H ^ (-a - ε / 2) := by rw [← Real.rpow_add hH]; congr 1; ring

end PrivateHelpers

/-! ### General-Position Schmidt Subspace Theorem -/

section GeneralPositionSubspace

variable {K F ι : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]
  [Algebra.IsAlgebraic K F] [Fintype ι]

private lemma schmidt_subspace_generalPosition_of_choice (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {IInf : InfinitePlace K → Type*} {IFin : FinitePlace K → Type*}
    (LInf : ∀ v, IInf v → Module.Dual F (ι → F)) (LFin : ∀ v, IFin v → Module.Dual F (ι → F))
    (hGPInf : ∀ v ∈ Sinf, LinearMap.IsInGeneralPosition (LInf v))
    (hGPFin : ∀ v ∈ Sfin, LinearMap.IsInGeneralPosition (LFin v))
    (θ1 : ∀ v : Sinf, Finset (IInf v.1)) (θ2 : ∀ v : Sfin, Finset (IFin v.1))
    (hcard1 : ∀ v : Sinf, (θ1 v).card = Fintype.card ι)
    (hcard2 : ∀ v : Sfin, (θ2 v).card = Fintype.card ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ x : ι → K, x ≠ 0 →
        (∏ v : Sinf, (∏ i ∈ θ1 v,
            LinearMap.normRatio (w v.1.1) (LInf v.1 i) (fun j ↦ algebraMap K F (x j))) ^
            v.1.mult) *
          (∏ v : Sfin, ∏ i ∈ θ2 v,
            LinearMap.normRatio (w v.1.1) (LFin v.1 i) (fun j ↦ algebraMap K F (x j))) ≤
          Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  let eInf (v : Sinf) : ι ≃ θ1 v := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard1 v])
  let eFin (v : Sfin) : ι ≃ θ2 v := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard2 v])
  let L_θ : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F) := fun a ↦
    if hinf : ∃ v : Sinf, v.1.1 = a then fun i ↦ LInf hinf.choose.1 (eInf hinf.choose i).1
    else if hfin : ∃ v : Sfin, v.1.1 = a then fun i ↦ LFin hfin.choose.1 (eFin hfin.choose i).1
    else fun _ ↦ 0
  have hL_inf (v : Sinf) : L_θ v.1.1 = fun i ↦ LInf v.1 (eInf v i).1 := by
    have hex : ∃ u : Sinf, u.1.1 = v.1.1 := ⟨v, rfl⟩
    simp only [L_θ, hex, dite_true]
    have hch : hex.choose = v := Subtype.ext (Subtype.ext hex.choose_spec)
    generalize hex.choose = u at hch ⊢; subst hch; rfl
  have hL_fin (v : Sfin) : L_θ v.1.1 = fun i ↦ LFin v.1 (eFin v i).1 := by
    have hno : ¬ ∃ u : Sinf, u.1.1 = v.1.1 :=
      fun ⟨u, hu⟩ ↦ finitePlace_val_ne_infinitePlace v.1 u.1 hu.symm
    have hex : ∃ u : Sfin, u.1.1 = v.1.1 := ⟨v, rfl⟩
    simp only [L_θ, hno, dite_false, hex, dite_true]
    have hch : hex.choose = v := Subtype.ext (Subtype.ext hex.choose_spec)
    generalize hex.choose = u at hch ⊢; subst hch; rfl
  obtain ⟨ℋ, hℋ_ne, hℋ_cov⟩ := schmidt_subspace_hyperplanes hι Sinf Sfin w hwInf hwFin L_θ
    (fun v hv ↦ by
      rw [hL_inf ⟨v, hv⟩]
      exact ((hGPInf v hv).linearIndependent_of_card_le (hcard1 ⟨v, hv⟩).le).comp
        (eInf ⟨v, hv⟩) (eInf ⟨v, hv⟩).injective)
    (fun v hv ↦ by
      rw [hL_fin ⟨v, hv⟩]
      exact ((hGPFin v hv).linearIndependent_of_card_le (hcard2 ⟨v, hv⟩).le).comp
        (eFin ⟨v, hv⟩) (eFin ⟨v, hv⟩).injective) hε
  refine ⟨ℋ, hℋ_ne, fun x hx hprod ↦ hℋ_cov x hx ?_⟩
  have heq : normApproxProd Sinf Sfin w L_θ x =
      (∏ v : Sinf, (∏ i ∈ θ1 v,
          LinearMap.normRatio (w v.1.1) (LInf v.1 i) (fun j ↦ algebraMap K F (x j))) ^
          v.1.mult) *
        (∏ v : Sfin, ∏ i ∈ θ2 v,
          LinearMap.normRatio (w v.1.1) (LFin v.1 i) (fun j ↦ algebraMap K F (x j))) := by
    rw [normApproxProd_def, ← Finset.prod_coe_sort Sinf, ← Finset.prod_coe_sort Sfin]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ congrArg (· ^ v.1.mult) ?_
      rw [hL_inf v, ← Finset.prod_coe_sort (θ1 v)]
      exact (Finset.prod_congr rfl fun i _ ↦
        (normRatio_algebraMap_eq (hwInf v.1 v.2) _ x).symm).trans
        (Equiv.prod_comp (eInf v) fun j : θ1 v ↦
          LinearMap.normRatio (w v.1.1) (LInf v.1 j.1) (fun k ↦ algebraMap K F (x k)))
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [hL_fin v, ← Finset.prod_coe_sort (θ2 v)]
      exact (Finset.prod_congr rfl fun i _ ↦
        (normRatio_algebraMap_eq (hwFin v.1 v.2) _ x).symm).trans
        (Equiv.prod_comp (eFin v) fun j : θ2 v ↦
          LinearMap.normRatio (w v.1.1) (LFin v.1 j.1) (fun k ↦ algebraMap K F (x k)))
  rwa [heq]

private lemma exists_generalPosition_pad {I : Type*} [Fintype I]
    {L : I → Module.Dual F (ι → F)} (hGP : LinearMap.IsInGeneralPosition L) :
    ∃ L' : Fin (max (Fintype.card I) (Fintype.card ι)) → Module.Dual F (ι → F),
      LinearMap.IsInGeneralPosition L' ∧
      ∀ (w : AbsoluteValue F ℝ) (x : ι → F),
        (∏ j, min 1 (LinearMap.normRatio w (L' j) x)) ≤
          ∏ i : I, min 1 (LinearMap.normRatio w (L i) x) := by
  classical
  by_cases hcard : Fintype.card ι ≤ Fintype.card I
  · have hmax : max (Fintype.card I) (Fintype.card ι) = Fintype.card I := max_eq_left hcard
    let e : Fin (max (Fintype.card I) (Fintype.card ι)) ≃ I :=
      (finCongr hmax).trans (Fintype.equivFin I).symm
    refine ⟨L ∘ e, (LinearMap.isInGeneralPosition_iff (L ∘ e)).mpr fun J hJ ↦ ?_, fun w x ↦
      le_of_eq (Equiv.prod_comp e fun i ↦ min 1 (LinearMap.normRatio w (L i) x))⟩
    have hJ' : (J.map e.toEmbedding).card ≤ Fintype.card ι := by simpa using hJ
    have hLI := hGP.linearIndependent_of_card_le hJ'
    let g : J → J.map e.toEmbedding := fun j ↦ ⟨e j.1, Finset.mem_map_of_mem _ j.2⟩
    have hg : Function.Injective g := fun a b hab ↦
      Subtype.ext (e.injective (congrArg Subtype.val hab))
    exact hLI.comp g hg
  · have hcard' : Fintype.card I ≤ Fintype.card ι := Nat.le_of_not_ge hcard
    have hmax : max (Fintype.card I) (Fintype.card ι) = Fintype.card ι := max_eq_right hcard'
    have hLI_univ := hGP.linearIndependent_of_card_le (J := Finset.univ) (by simpa using hcard')
    have hLI : LinearIndependent F L :=
      hLI_univ.comp (fun i : I ↦ (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset I)))
        (fun _ _ h ↦ congrArg Subtype.val h)
    let T : Set (Module.Dual F (ι → F)) := hLI.linearIndepOn_id.extend (Set.subset_univ _)
    let B : Module.Basis T F (Module.Dual F (ι → F)) := Module.Basis.extend hLI.linearIndepOn_id
    have : Finite T := Module.Finite.finite_basis B
    let : Fintype T := Fintype.ofFinite T
    have hcardT : Fintype.card T = Fintype.card ι := by
      rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq,
        Module.finrank_fintype_fun_eq_card]
    let e : Fin (max (Fintype.card I) (Fintype.card ι)) ≃ T :=
      (finCongr (hmax.trans hcardT.symm)).trans (Fintype.equivFin T).symm
    let L' : Fin (max (Fintype.card I) (Fintype.card ι)) → Module.Dual F (ι → F) :=
      fun j ↦ B (e j)
    refine ⟨L', LinearMap.IsInGeneralPosition.of_linearIndependent
      (B.linearIndependent.comp e e.injective), fun w x ↦ ?_⟩
    let f : I ↪ Fin (max (Fintype.card I) (Fintype.card ι)) :=
      ⟨fun i ↦ e.symm ⟨L i, hLI.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩,
        fun a b hab ↦ hLI.injective (congrArg Subtype.val (e.symm.injective hab))⟩
    have hLf : ∀ i : I, L' (f i) = L i := fun i ↦ by
      have hf : f i = e.symm ⟨L i, hLI.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩ :=
        rfl
      change B (e (f i)) = L i
      rw [hf, e.apply_symm_apply]
      exact Module.Basis.extend_apply_self hLI.linearIndepOn_id _
    have hsplit :
        (∏ j : Fin (max (Fintype.card I) (Fintype.card ι)),
            min 1 (LinearMap.normRatio w (L' j) x)) =
          (∏ j ∈ Finset.univ.map f, min 1 (LinearMap.normRatio w (L' j) x)) *
            ∏ j ∈ Finset.univ \ Finset.univ.map f, min 1 (LinearMap.normRatio w (L' j) x) :=
      (Finset.prod_mul_prod_compl (Finset.univ.map f) _).symm.trans
        (by rw [Finset.compl_eq_univ_sdiff])
    rw [hsplit]
    have hmap_eq : (∏ j ∈ Finset.univ.map f, min 1 (LinearMap.normRatio w (L' j) x)) =
        ∏ i : I, min 1 (LinearMap.normRatio w (L i) x) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [hLf i]
    rw [hmap_eq]
    have hnn : 0 ≤ ∏ i : I, min 1 (LinearMap.normRatio w (L i) x) :=
      Finset.prod_nonneg fun _ _ ↦ le_min zero_le_one (LinearMap.normRatio_nonneg _ _ _)
    have hle1 : (∏ j ∈ Finset.univ \ Finset.univ.map f,
        min 1 (LinearMap.normRatio w (L' j) x)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ le_min zero_le_one (LinearMap.normRatio_nonneg _ _ _))
        (fun _ _ ↦ min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left hle1 hnn).trans_eq (mul_one _)

private theorem schmidt_subspace_generalPosition_of_card_le (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {IInf : InfinitePlace K → Type*} [∀ v, Fintype (IInf v)]
    {IFin : FinitePlace K → Type*} [∀ v, Fintype (IFin v)]
    (LInf : ∀ v, IInf v → Module.Dual F (ι → F)) (LFin : ∀ v, IFin v → Module.Dual F (ι → F))
    (hGPInf : ∀ v ∈ Sinf, LinearMap.IsInGeneralPosition (LInf v))
    (hGPFin : ∀ v ∈ Sfin, LinearMap.IsInGeneralPosition (LFin v))
    (hCardInf : ∀ v ∈ Sinf, Fintype.card ι ≤ Fintype.card (IInf v))
    (hCardFin : ∀ v ∈ Sfin, Fintype.card ι ≤ Fintype.card (IFin v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ x : ι → K, x ≠ 0 →
        genPosApproxProd Sinf Sfin w LInf LFin x ≤
          Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  choose CInf hCInf_pos hCInf_bound using fun v : Sinf ↦
    (hGPInf v.1 v.2).exists_subset_prod_normRatio_le (w v.1.1) (hCardInf v.1 v.2)
  choose CFin hCFin_pos hCFin_bound using fun v : Sfin ↦
    (hGPFin v.1 v.2).exists_subset_prod_normRatio_le (w v.1.1) (hCardFin v.1 v.2)
  let C₀ : ℝ := (∏ v : Sinf, CInf v ^ v.1.mult) * ∏ v : Sfin, CFin v
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (hCInf_pos v) _)
      (Finset.prod_pos fun v _ ↦ hCFin_pos v)
  let B : ℝ := (max 1 C₀) ^ (2 / ε)
  obtain ⟨ℋ_bdd, hℋ_bdd_ne, hℋ_bdd_cov⟩ :=
    exists_finset_hyperplanes_covering_mulHeight_le (K := K) (ι := ι) hι B
  let ΘInf : Finset (∀ v : Sinf, Finset (IInf v.1)) :=
    Fintype.piFinset fun v : Sinf ↦ Finset.univ.powersetCard (Fintype.card ι)
  let ΘFin : Finset (∀ v : Sfin, Finset (IFin v.1)) :=
    Fintype.piFinset fun v : Sfin ↦ Finset.univ.powersetCard (Fintype.card ι)
  let Θ := ΘInf ×ˢ ΘFin
  choose ℋ_θ hℋ_θ using fun θ (hθ : θ ∈ Θ) ↦
    schmidt_subspace_generalPosition_of_choice hι Sinf Sfin w hwInf hwFin LInf LFin hGPInf hGPFin
      θ.1 θ.2
      (fun v ↦ (Finset.mem_powersetCard.mp
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hθ).1 v)).2)
      (fun v ↦ (Finset.mem_powersetCard.mp
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hθ).2 v)).2)
      (half_pos hε)
  refine ⟨ℋ_bdd ∪ Θ.attach.biUnion fun θ ↦ ℋ_θ θ.1 θ.2, fun φ hφ ↦ ?_, fun x hx hgp ↦ ?_⟩
  · rcases Finset.mem_union.mp hφ with h1 | h2
    · exact hℋ_bdd_ne φ h1
    · obtain ⟨θ, _, hφθ⟩ := Finset.mem_biUnion.mp h2; exact (hℋ_θ θ.1 θ.2).1 φ hφθ
  · by_cases hH : Height.mulHeight x ≤ B
    · obtain ⟨φ, hφ, hφx⟩ := hℋ_bdd_cov x hx hH
      exact ⟨φ, Finset.mem_union_left _ hφ, hφx⟩
    push Not at hH
    set y : ι → F := fun j ↦ algebraMap K F (x j)
    have hy : y ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
      exact fun h ↦ hj₀ ((RingHom.injective (algebraMap K F))
        ((congrFun h j₀).trans (map_zero _).symm))
    choose θ1 hθ1_card hθ1_le using fun v : Sinf ↦ hCInf_bound v hy
    choose θ2 hθ2_card hθ2_le using fun v : Sfin ↦ hCFin_bound v hy
    have hθ_mem : (θ1, θ2) ∈ Θ := Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun v ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hθ1_card v⟩,
       Fintype.mem_piFinset.mpr fun v ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hθ2_card v⟩⟩
    have hinf_le : (∏ v : Sinf, (∏ i ∈ θ1 v, LinearMap.normRatio (w v.1.1) (LInf v.1 i) y) ^
          v.1.mult) ≤
        (∏ v : Sinf, CInf v ^ v.1.mult) *
          ∏ v ∈ Sinf, (∏ i : IInf v, min 1 (w v.1 (LInf v i y) /
            (LinearMap.absNorm (w v.1) (LInf v i) * ⨆ j, v (x j)))) ^ v.mult := by
      rw [← Finset.prod_coe_sort Sinf, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun v _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦ LinearMap.normRatio_nonneg _ _ _) _)
        fun v _ ↦ by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ LinearMap.normRatio_nonneg _ _ _)
            ((hθ1_le v).trans_eq (congrArg (CInf v * ·) (Finset.prod_congr rfl fun i _ ↦
              congrArg (min 1) (normRatio_algebraMap_eq (hwInf v.1 v.2) _ x)))) _
    have hfin_le : (∏ v : Sfin, ∏ i ∈ θ2 v, LinearMap.normRatio (w v.1.1) (LFin v.1 i) y) ≤
        (∏ v : Sfin, CFin v) *
          ∏ v ∈ Sfin, ∏ i : IFin v, min 1 (w v.1 (LFin v i y) /
            (LinearMap.absNorm (w v.1) (LFin v i) * ⨆ j, v (x j))) := by
      rw [← Finset.prod_coe_sort Sfin, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun v _ ↦ Finset.prod_nonneg fun i _ ↦ LinearMap.normRatio_nonneg _ _ _)
        fun v _ ↦ (hθ2_le v).trans_eq (congrArg (CFin v * ·) (Finset.prod_congr rfl fun i _ ↦
          congrArg (min 1) (normRatio_algebraMap_eq (hwFin v.1 v.2) _ x)))
    have hprod_le : (∏ v : Sinf, (∏ i ∈ θ1 v, LinearMap.normRatio (w v.1.1) (LInf v.1 i) y) ^
            v.1.mult) *
          (∏ v : Sfin, ∏ i ∈ θ2 v, LinearMap.normRatio (w v.1.1) (LFin v.1 i) y) ≤
        C₀ * genPosApproxProd Sinf Sfin w LInf LFin x :=
      (mul_le_mul hinf_le hfin_le
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ LinearMap.normRatio_nonneg _ _ _)
        (mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hCInf_pos v).le _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦
            le_min zero_le_one (div_nonneg (apply_nonneg _ _)
              (mul_nonneg (LinearMap.absNorm_nonneg _ _)
                (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)))) _))).trans_eq
        (by rw [genPosApproxProd_def]; dsimp only [C₀]; ring)
    have hθ_ineq := (hprod_le.trans (mul_le_mul_of_nonneg_left hgp hC₀_pos.le)).trans
      (mul_rpow_le_half_eps (Height.mulHeight_pos x) hε hH)
    obtain ⟨φ, hφ_mem, hφx⟩ := (hℋ_θ (θ1, θ2) hθ_mem).2 x hx hθ_ineq
    exact ⟨φ, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨(θ1, θ2), hθ_mem⟩, Finset.mem_attach _ _, hφ_mem⟩), hφx⟩

/-- **General-Position Schmidt Subspace Theorem** for arbitrary finite families of linear forms:
for any number field `K`, algebraic extension `F / K`, dimension `2 ≤ Fintype.card ι`, finite
place sets `Sinf`, `Sfin` with extensions `w v.1` lying over `v.1`, and arbitrary finite families
`LInf v` (`v ∈ Sinf`) and `LFin v` (`v ∈ Sfin`) of linear forms in general position over `F`
(of any finite cardinality, including `< Fintype.card ι`), for every `ε > 0` there exist finitely
many nonzero `K`-linear forms on `K^ι` whose kernels cover every nonzero `x : ι → K` satisfying
`genPosApproxProd Sinf Sfin w LInf LFin x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)`. -/
theorem schmidt_subspace_generalPosition (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {IInf : InfinitePlace K → Type*} [∀ v, Fintype (IInf v)]
    {IFin : FinitePlace K → Type*} [∀ v, Fintype (IFin v)]
    (LInf : ∀ v, IInf v → Module.Dual F (ι → F)) (LFin : ∀ v, IFin v → Module.Dual F (ι → F))
    (hGPInf : ∀ v ∈ Sinf, LinearMap.IsInGeneralPosition (LInf v))
    (hGPFin : ∀ v ∈ Sfin, LinearMap.IsInGeneralPosition (LFin v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ x : ι → K, x ≠ 0 →
        genPosApproxProd Sinf Sfin w LInf LFin x ≤
          Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  let IInf' : InfinitePlace K → Type := fun v ↦ Fin (max (Fintype.card (IInf v)) (Fintype.card ι))
  let IFin' : FinitePlace K → Type := fun v ↦ Fin (max (Fintype.card (IFin v)) (Fintype.card ι))
  let LInf' : ∀ v, IInf' v → Module.Dual F (ι → F) := fun v ↦
    if hv : v ∈ Sinf then (exists_generalPosition_pad (hGPInf v hv)).choose else fun _ ↦ 0
  let LFin' : ∀ v, IFin' v → Module.Dual F (ι → F) := fun v ↦
    if hv : v ∈ Sfin then (exists_generalPosition_pad (hGPFin v hv)).choose else fun _ ↦ 0
  have hGPInf' : ∀ v ∈ Sinf, LinearMap.IsInGeneralPosition (LInf' v) := fun v hv ↦ by
    simpa [LInf', hv] using (exists_generalPosition_pad (hGPInf v hv)).choose_spec.1
  have hGPFin' : ∀ v ∈ Sfin, LinearMap.IsInGeneralPosition (LFin' v) := fun v hv ↦ by
    simpa [LFin', hv] using (exists_generalPosition_pad (hGPFin v hv)).choose_spec.1
  obtain ⟨ℋ, hℋ_ne, hℋ_cov⟩ := schmidt_subspace_generalPosition_of_card_le hι Sinf Sfin w hwInf
    hwFin LInf' LFin' hGPInf' hGPFin'
    (fun v _ ↦ by simp [IInf'])
    (fun v _ ↦ by simp [IFin']) hε
  refine ⟨ℋ, hℋ_ne, fun x hx hgp ↦ hℋ_cov x hx (le_trans ?_ hgp)⟩
  rw [genPosApproxProd_def, genPosApproxProd_def]
  set y : ι → F := fun j ↦ algebraMap K F (x j)
  have hfac_nn {v : AbsoluteValue K ℝ} {φ : Module.Dual F (ι → F)} :
      0 ≤ min 1 (w v (φ y) / (LinearMap.absNorm (w v) φ * ⨆ j, v (x j))) :=
    le_min zero_le_one (div_nonneg (apply_nonneg _ _)
      (mul_nonneg (LinearMap.absNorm_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)))
  have hInf_le :
      (∏ v ∈ Sinf, (∏ i : IInf' v, min 1 (w v.1 (LInf' v i y) /
          (LinearMap.absNorm (w v.1) (LInf' v i) * ⨆ j, v (x j)))) ^ v.mult) ≤
        ∏ v ∈ Sinf, (∏ i : IInf v, min 1 (w v.1 (LInf v i y) /
          (LinearMap.absNorm (w v.1) (LInf v i) * ⨆ j, v (x j)))) ^ v.mult := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦ hfac_nn) _)
      fun v hv ↦ pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ hfac_nn) ?_ _
    have hpad := (exists_generalPosition_pad (hGPInf v hv)).choose_spec.2 (w v.1) y
    have hL : LInf' v = (exists_generalPosition_pad (hGPInf v hv)).choose := by simp [LInf', hv]
    rw [hL]
    refine (Finset.prod_congr rfl fun j _ ↦
      congrArg (min 1) (normRatio_algebraMap_eq (hwInf v hv) _ x).symm).trans_le ?_
    exact hpad.trans_eq (Finset.prod_congr rfl fun i _ ↦
      congrArg (min 1) (normRatio_algebraMap_eq (hwInf v hv) _ x))
  have hFin_le :
      (∏ v ∈ Sfin, ∏ i : IFin' v, min 1 (w v.1 (LFin' v i y) /
          (LinearMap.absNorm (w v.1) (LFin' v i) * ⨆ j, v (x j)))) ≤
        ∏ v ∈ Sfin, ∏ i : IFin v, min 1 (w v.1 (LFin v i y) /
          (LinearMap.absNorm (w v.1) (LFin v i) * ⨆ j, v (x j))) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hfac_nn) fun v hv ↦ ?_
    have hpad := (exists_generalPosition_pad (hGPFin v hv)).choose_spec.2 (w v.1) y
    have hL : LFin' v = (exists_generalPosition_pad (hGPFin v hv)).choose := by simp [LFin', hv]
    rw [hL]
    refine (Finset.prod_congr rfl fun j _ ↦
      congrArg (min 1) (normRatio_algebraMap_eq (hwFin v hv) _ x).symm).trans_le ?_
    exact hpad.trans_eq (Finset.prod_congr rfl fun i _ ↦
      congrArg (min 1) (normRatio_algebraMap_eq (hwFin v hv) _ x))
  exact mul_le_mul hInf_le hFin_le
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hfac_nn)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦ hfac_nn) _)

/-- **Projective General-Position Schmidt Subspace Theorem**: projective-space formulation of
`NumberField.schmidt_subspace_generalPosition`. -/
theorem schmidt_subspace_generalPosition_projectivization (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {IInf : InfinitePlace K → Type*} [∀ v, Fintype (IInf v)]
    {IFin : FinitePlace K → Type*} [∀ v, Fintype (IFin v)]
    (LInf : ∀ v, IInf v → Module.Dual F (ι → F)) (LFin : ∀ v, IFin v → Module.Dual F (ι → F))
    (hGPInf : ∀ v ∈ Sinf, LinearMap.IsInGeneralPosition (LInf v))
    (hGPFin : ∀ v ∈ Sfin, LinearMap.IsInGeneralPosition (LFin v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ p : Projectivization K (ι → K),
        genPosApproxProd Sinf Sfin w LInf LFin p.rep ≤
          Projectivization.mulHeight p ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  obtain ⟨ℋ, hℋ_ne, hℋ_cov⟩ := schmidt_subspace_generalPosition hι Sinf Sfin w hwInf hwFin
    LInf LFin hGPInf hGPFin hε
  refine ⟨ℋ, hℋ_ne, fun p hp ↦ ?_⟩
  obtain ⟨φ, hφ, h0⟩ := hℋ_cov p.rep p.rep_ne_zero (projMulHeight_eq_rep p ▸ hp)
  exact ⟨φ, hφ, (Projectivization.memHyperplane_iff φ p).mpr h0⟩

end GeneralPositionSubspace

/-! ### Number-Field Simultaneous $S$-Adic Roth–Ridout–LeVeque Theorem -/

section SimultaneousRidout

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]

/-- **Number-Field Simultaneous $S$-adic Roth–Ridout–LeVeque Theorem** (relative-height form):
for any number field `K`, algebraic extension `F / K`, finite sets of infinite and finite places
`Sinf` and `Sfin` with extensions `w v.1` lying over `v.1`, place-dependent algebraic targets
`α v.1 ∈ F`, and `ε > 0`, only finitely many `β ∈ K` satisfy
`(∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
 (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))) ≤ Height.mulHeight₁ β ^ (-2 - ε)`. -/
theorem finite_simultaneous_ridout (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {ε : ℝ} (hε : 0 < ε) :
    {β : K |
      (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))) ≤
        Height.mulHeight₁ β ^ (-(2 : ℝ) - ε)}.Finite := by
  classical
  let stratum : Finset (InfinitePlace K) × Finset (FinitePlace K) → Set K := fun S ↦
    {β : K |
      (∏ v ∈ S.1, w v.1 (algebraMap K F β - α v.1) ^ v.mult) *
        (∏ v ∈ S.2, w v.1 (algebraMap K F β - α v.1)) ≤
        Height.mulHeight₁ β ^ (-(2 : ℝ) - ε)}
  have hcov : {β : K |
      (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))) ≤
        Height.mulHeight₁ β ^ (-(2 : ℝ) - ε)} ⊆
      ⋃ S ∈ Sinf.powerset ×ˢ Sfin.powerset, stratum S := by
    intro β hβ
    let pInf : InfinitePlace K → Prop := fun v ↦ w v.1 (algebraMap K F β - α v.1) < 1
    let pFin : FinitePlace K → Prop := fun v ↦ w v.1 (algebraMap K F β - α v.1) < 1
    let S' : Finset (InfinitePlace K) × Finset (FinitePlace K) :=
      (Sinf.filter pInf, Sfin.filter pFin)
    refine Set.mem_biUnion (x := S') (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset pInf Sinf),
       Finset.mem_powerset.mpr (Finset.filter_subset pFin Sfin)⟩) ?_
    have hinf_eq : (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) =
        ∏ v ∈ S'.1, w v.1 (algebraMap K F β - α v.1) ^ v.mult := by
      rw [← Finset.prod_filter_mul_prod_filter_not Sinf pInf]
      have h1 : (∏ v ∈ Sinf.filter pInf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) =
          ∏ v ∈ S'.1, w v.1 (algebraMap K F β - α v.1) ^ v.mult :=
        Finset.prod_congr rfl fun v hv ↦ by rw [min_eq_right (Finset.mem_filter.mp hv).2.le]
      have h2 : (∏ v ∈ Sinf.filter (fun v ↦ ¬ pInf v),
          min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          rw [min_eq_left (not_lt.mp (Finset.mem_filter.mp hv).2), one_pow]
      rw [h1, h2, mul_one]
    have hfin_eq : (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))) =
        ∏ v ∈ S'.2, w v.1 (algebraMap K F β - α v.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Sfin pFin]
      have h1 : (∏ v ∈ Sfin.filter pFin, min 1 (w v.1 (algebraMap K F β - α v.1))) =
          ∏ v ∈ S'.2, w v.1 (algebraMap K F β - α v.1) :=
        Finset.prod_congr rfl fun v hv ↦ min_eq_right (Finset.mem_filter.mp hv).2.le
      have h2 : (∏ v ∈ Sfin.filter (fun v ↦ ¬ pFin v),
          min 1 (w v.1 (algebraMap K F β - α v.1))) = 1 :=
        Finset.prod_eq_one fun v hv ↦ min_eq_left (not_lt.mp (Finset.mem_filter.mp hv).2)
      rw [h1, h2, mul_one]
    change (∏ v ∈ S'.1, _) * (∏ v ∈ S'.2, _) ≤ _
    rwa [← hinf_eq, ← hfin_eq]
  refine Set.Finite.subset
    ((Sinf.powerset ×ˢ Sfin.powerset).finite_toSet.biUnion fun S hS ↦ ?_) hcov
  obtain ⟨hS1, hS2⟩ := Finset.mem_product.mp hS
  let L : AbsoluteValue K ℝ → Fin 2 → Module.Dual F (Fin 2 → F) := fun v ↦
    ![LinearMap.proj (R := F) (0 : Fin 2) - α v • LinearMap.proj (R := F) (1 : Fin 2),
      LinearMap.proj (R := F) (1 : Fin 2)]
  have hLI (v : AbsoluteValue K ℝ) : LinearIndependent F (L v) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i
      · simpa [L, Fin.sum_univ_two] using LinearMap.congr_fun hc ![1, 0]
      · simpa [L, Fin.sum_univ_two] using LinearMap.congr_fun hc ![α v, 1]
  obtain ⟨ℋ, hℋ_ne, hℋ_cov⟩ := schmidt_subspace_hyperplanes (K := K) (F := F) (ι := Fin 2)
    (by decide) S.1 S.2 w (fun v hv ↦ hwInf v (Finset.mem_powerset.mp hS1 hv))
    (fun v hv ↦ hwFin v (Finset.mem_powerset.mp hS2 hv))
    L (fun v _ ↦ hLI v.1) (fun v _ ↦ hLI v.1) hε
  have hstratum_cov : stratum S ⊆ ⋃ φ ∈ ℋ, {β : K | φ ![β, 1] = 0} := by
    intro β hβ
    set x : Fin 2 → K := ![β, 1]
    have hx : x ≠ 0 := fun h ↦ one_ne_zero (α := K) (congrFun h 1)
    have hfac_nn (v : AbsoluteValue K ℝ) (i : Fin 2) :
        0 ≤ w v (L v i fun j ↦ algebraMap K F (x j)) /
          (LinearMap.absNorm (w v) (L v i) * ⨆ j : Fin 2, v (x j)) :=
      div_nonneg (apply_nonneg _ _) (mul_nonneg (LinearMap.absNorm_nonneg _ _)
        (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))
    have hlocal (v : AbsoluteValue K ℝ) :
        ∏ i : Fin 2, w v (L v i fun j ↦ algebraMap K F (x j)) /
          (LinearMap.absNorm (w v) (L v i) * ⨆ j : Fin 2, v (x j)) ≤
          w v (algebraMap K F β - α v) := by
      have hsup1 : 1 ≤ ⨆ j : Fin 2, v (x j) := by
        simpa [x] using le_ciSup (f := fun j : Fin 2 ↦ v (x j)) (Finite.bddAbove_range _) 1
      have hL0 : 1 ≤ LinearMap.absNorm (w v) (L v 0) := by
        simpa [L] using LinearMap.le_absNorm (w v) (L v 0) 0
      have hL1 : 1 ≤ LinearMap.absNorm (w v) (L v 1) := by simp [L]
      rw [Fin.prod_univ_two]
      have hf0 : w v (L v 0 fun j ↦ algebraMap K F (x j)) /
            (LinearMap.absNorm (w v) (L v 0) * ⨆ j : Fin 2, v (x j)) ≤
          w v (algebraMap K F β - α v) := by
        rw [show (L v 0 fun j ↦ algebraMap K F (x j)) = algebraMap K F β - α v by simp [L, x]]
        exact div_le_self (apply_nonneg _ _) (one_le_mul_of_one_le_of_one_le hL0 hsup1)
      have hf1 : w v (L v 1 fun j ↦ algebraMap K F (x j)) /
            (LinearMap.absNorm (w v) (L v 1) * ⨆ j : Fin 2, v (x j)) ≤ 1 := by
        rw [show (L v 1 fun j ↦ algebraMap K F (x j)) = 1 by simp [L, x], map_one]
        exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le hL1 hsup1)
      exact (mul_le_mul_of_nonneg_left hf1 (hfac_nn v 0)).trans (by rwa [mul_one])
    have hnorm_le : normApproxProd S.1 S.2 w L x ≤
        Height.mulHeight x ^ (-(Fintype.card (Fin 2) : ℝ) - ε) := by
      rw [normApproxProd_def, (Height.mulHeight₁_eq_mulHeight β).symm, Fintype.card_fin,
        Nat.cast_ofNat]
      refine le_trans (mul_le_mul ?_ ?_
        (Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun i _ ↦ hfac_nn v.1 i)
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg _ _) _)) hβ
      · exact Finset.prod_le_prod₀
          (fun v _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦ hfac_nn v.1 i) _)
          fun v _ ↦ pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ hfac_nn v.1 i) (hlocal v.1) _
      · exact Finset.prod_le_prod₀
          (fun v _ ↦ Finset.prod_nonneg fun i _ ↦ hfac_nn v.1 i) fun v _ ↦ hlocal v.1
    obtain ⟨φ, hφ_mem, hφx⟩ := hℋ_cov x hx hnorm_le
    exact Set.mem_biUnion hφ_mem hφx
  refine Set.Finite.subset (ℋ.finite_toSet.biUnion fun φ hφ ↦ Set.Subsingleton.finite ?_)
    hstratum_cov
  intro β₁ hβ₁ β₂ hβ₂; by_contra hne
  have hsub : φ (![β₁, 1] - ![β₂, 1]) = 0 := by rw [map_sub, hβ₁, hβ₂, sub_zero]
  rw [show (![β₁, 1] : Fin 2 → K) - ![β₂, 1] = (β₁ - β₂) • ![1, 0] by ext i; fin_cases i <;> simp,
    map_smul, smul_eq_mul] at hsub
  have h10 : φ ![1, 0] = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have h01 : φ ![0, 1] = 0 := by
    have h : φ ![β₁, 1] = 0 := hβ₁
    rwa [show (![β₁, 1] : Fin 2 → K) = β₁ • ![1, 0] + ![0, 1] by ext i; fin_cases i <;> simp,
      map_add, map_smul, h10, smul_zero, zero_add] at h
  refine hℋ_ne φ hφ (LinearMap.ext fun y ↦ ?_)
  rw [show y = y 0 • ![1, 0] + y 1 • ![0, 1] by ext i; fin_cases i <;> simp,
    map_add, map_smul, map_smul, h10, h01, smul_zero, smul_zero, add_zero, LinearMap.zero_apply]

/-- **Number-Field Simultaneous $S$-adic Roth–Ridout–LeVeque Theorem** (absolute-height form):
equivalent formulation of `NumberField.finite_simultaneous_ridout` using the absolute multiplicative
Weil height `NumberField.absMulHeight₁ β` and degree-normalized exponents
`v.mult / [K : ℚ]` (at `v ∈ Sinf`) and `1 / [K : ℚ]` (at `v ∈ Sfin`). -/
theorem finite_simultaneous_ridout_abs (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {ε : ℝ} (hε : 0 < ε) :
    {β : K |
      (∏ v ∈ Sinf,
          min 1 (w v.1 (algebraMap K F β - α v.1)) ^ ((v.mult : ℝ) / Module.finrank ℚ K)) *
        (∏ v ∈ Sfin,
          min 1 (w v.1 (algebraMap K F β - α v.1)) ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
        NumberField.absMulHeight₁ β ^ (-(2 : ℝ) - ε)}.Finite := by
  refine (finite_simultaneous_ridout Sinf Sfin w hwInf hwFin α hε).subset fun β hβ ↦ ?_
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hmin_nn (v : AbsoluteValue K ℝ) : 0 ≤ min 1 (w v (algebraMap K F β - α v)) :=
    le_min zero_le_one (apply_nonneg _ _)
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (hmin_nn v.1) _)
      (Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (hmin_nn v.1) _)) hβ hd_pos.le
  rw [Real.mul_rpow
      (Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (hmin_nn v.1) _)
      (Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (hmin_nn v.1) _),
    ← Real.finsetProd_rpow _ _ (fun v _ ↦ Real.rpow_nonneg (hmin_nn v.1) _),
    ← Real.finsetProd_rpow _ _ (fun v _ ↦ Real.rpow_nonneg (hmin_nn v.1) _)] at hpow
  have hinf_simp : (∏ v ∈ Sinf,
      (min 1 (w v.1 (algebraMap K F β - α v.1)) ^ ((v.mult : ℝ) / d)) ^ d) =
      ∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult :=
    Finset.prod_congr rfl fun v _ ↦ by
      rw [← Real.rpow_mul (hmin_nn v.1), div_mul_cancel₀ _ hd_pos.ne', Real.rpow_natCast]
  have hfin_simp : (∏ v ∈ Sfin,
      (min 1 (w v.1 (algebraMap K F β - α v.1)) ^ d⁻¹) ^ d) =
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) :=
    Finset.prod_congr rfl fun v _ ↦ by
      rw [← Real.rpow_mul (hmin_nn v.1), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hrhs_simp : (NumberField.absMulHeight₁ β ^ (-(2 : ℝ) - ε)) ^ d =
      Height.mulHeight₁ β ^ (-(2 : ℝ) - ε) := by
    rw [NumberField.absMulHeight₁_eq_rpow,
      ← Real.rpow_mul (Height.mulHeight₁_nonneg β),
      ← Real.rpow_mul (Height.mulHeight₁_nonneg β)]
    congr 1; dsimp only [d]
    have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
  change (∏ v ∈ Sinf, _) * (∏ v ∈ Sfin, _) ≤ _
  rwa [hinf_simp, hfin_simp, hrhs_simp] at hpow

end SimultaneousRidout

end NumberField
