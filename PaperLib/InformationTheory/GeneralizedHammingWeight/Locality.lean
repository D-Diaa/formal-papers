module

public import PaperLib.InformationTheory.LocallyRepairableCode.BlockLocality
public import PaperLib.InformationTheory.LocallyRepairableCode.InfoLocality
public import TauCeti.InformationTheory.Coding.DirectSum

import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Generalized Hamming Weights of Locally Repairable Codes

This module establishes the Hao--Chen generalized Hamming weight lower bound for linear locally
repairable codes and Singleton-optimal LRCs, reindexing invariance, shortening and puncturing
inequalities for `TauCeti.generalizedHammingWeight`, and the $(r, 2)_a$ all-symbol locality bridge
to `TauCeti.HasLocality`.

## Main declarations

* Reindexing, shortening, and puncturing: `generalizedHammingWeight_reindex` and
  shortening/puncturing inequalities for `TauCeti.generalizedHammingWeight`
  (`*_shorten_*`, `*_puncture_*`).
* Hao--Chen LRC bounds: `generalizedHammingWeight_ge_of_hasLocality`,
  `ceil_mul_sub_add_one_div_eq`, `generalizedHammingWeight_ge_of_isOptimalLRC`, and
  `generalizedHammingWeight_ge_of_isOptimalLRC_ceil`.
* $(r, 2)_a$ all-symbol locality bridge: `hasLocality_of_hasAllSymbolLocality`,
  `isOptimalLRC_of_isOptimalAllSymbolLocalCode`, and the corresponding Hao--Chen specializations
  (`*_hasAllSymbolLocality`, `*_isOptimalAllSymbolLocalCode*`).
-/

public section

namespace InformationTheory

open TauCeti

/-! ### Reindexing, shortening, and puncturing GHW lemmas -/

section ReindexShortenPuncture

private lemma subcodeSupport_reindex {F ι κ : Type*} [Field F]
    (D : LinearCode F ι) (e : κ ≃ ι) :
    subcodeSupport (TauCeti.reindex D e) = e.symm '' subcodeSupport D := by
  ext k; simp only [mem_subcodeSupport, mem_reindex, Set.mem_image]
  exact ⟨fun ⟨y, ⟨x, hxD, hxy⟩, hyk⟩ ↦
      ⟨e k, ⟨x, hxD, (hxy k).symm ▸ hyk⟩, e.symm_apply_apply k⟩,
    fun ⟨i, ⟨x, hxD, hxi⟩, hi⟩ ↦ ⟨x ∘ e, ⟨x, hxD, fun _ ↦ rfl⟩, by simpa [← hi] using hxi⟩⟩

/-- Coordinate reindexing preserves every generalized Hamming weight of `C`. -/
@[simp]
theorem generalizedHammingWeight_reindex {F ι κ : Type*} [Field F]
    (C : LinearCode F ι) (e : κ ≃ ι) (j : ℕ) :
    TauCeti.generalizedHammingWeight (TauCeti.reindex C e) j =
      TauCeti.generalizedHammingWeight C j := by
  rw [TauCeti.generalizedHammingWeight_def, TauCeti.generalizedHammingWeight_def]
  congr 1; ext w; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D', hD'C, hdim, hw⟩
    have hDC : TauCeti.reindex D' e.symm ≤ C := by
      have h1 := TauCeti.reindex_mono hD'C e.symm
      rwa [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl] at h1
    refine ⟨TauCeti.reindex D' e.symm, hDC, by simpa using hdim, ?_⟩
    rw [← hw, subcodeSupport_reindex, Set.ncard_image_of_injective _ e.symm.symm.injective]
  · rintro ⟨D, hDC, hdim, hw⟩
    refine ⟨TauCeti.reindex D e, TauCeti.reindex_mono hDC e, by simpa using hdim, ?_⟩
    rw [← hw, subcodeSupport_reindex, Set.ncard_image_of_injective _ e.symm.injective]

private lemma finrank_map_eq_of_disjoint_ker {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) {K : Submodule F V} [Module.Finite F K]
    (hker : K ⊓ LinearMap.ker f = ⊥) : Module.finrank F (K.map f) = Module.finrank F K := by
  have hker' : LinearMap.ker (f.domRestrict K) = ⊥ := eq_bot_iff.mpr fun x hx ↦
    (Submodule.mem_bot F).mpr <| Subtype.ext <| (Submodule.mem_bot F).mp <|
      hker ▸ ⟨x.2, LinearMap.mem_ker.mp hx⟩
  have hrn := (f.domRestrict K).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, hker', finrank_bot, add_zero] at hrn

private noncomputable def extendByZeroLinear {F ι : Type*} [Field F] (S : Set ι) :
    (↥S → F) →ₗ[F] (ι → F) := by
  classical
  exact
    { toFun := fun y i ↦ if h : i ∈ S then y ⟨i, h⟩ else 0
      map_add' := fun _ _ ↦ by ext i; by_cases h : i ∈ S <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i; by_cases h : i ∈ S <;> simp [h] }

/-- If `j ≤ Module.finrank F (TauCeti.shorten C S)`, then `TauCeti.generalizedHammingWeight C j`
is at most `TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j`. -/
theorem generalizedHammingWeight_le_generalizedHammingWeight_shorten
    {F ι : Type*} [Field F] [Finite ι] {C : LinearCode F ι} {S : Set ι} {j : ℕ}
    (hj : j ≤ Module.finrank F (TauCeti.shorten C S)) :
    TauCeti.generalizedHammingWeight C j ≤
      TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j := by
  classical
  obtain ⟨D', hD'C, hdim', hcard'⟩ :=
    exists_subcode_ncard_subcodeSupport_eq (TauCeti.shorten C S) hj
  let extS := extendByZeroLinear (F := F) S
  have hext_inj : Function.Injective extS := fun _ _ h ↦ by
    ext ⟨i, hi⟩; simpa [extS, extendByZeroLinear, hi] using congrFun h i
  have hDC : D'.map extS ≤ C := fun _ ⟨y, hyD', hy⟩ ↦ by
    rcases mem_shorten.mp (hD'C hyD') with ⟨x, hxC, hx0, hxy⟩
    have hxeq : extS y = x := by
      ext i; by_cases hi : i ∈ S
      · simp [extS, extendByZeroLinear, hi, (hxy ⟨i, hi⟩).symm]
      · simp [extS, extendByZeroLinear, hi, hx0 i hi]
    exact hy ▸ hxeq ▸ hxC
  have hdim : Module.finrank F (D'.map extS) = j := (finrank_map_eq_of_disjoint_ker extS
    (by rw [LinearMap.ker_eq_bot.mpr hext_inj, inf_bot_eq])).trans hdim'
  have hsupp : subcodeSupport (D'.map extS) = Subtype.val '' subcodeSupport D' := by
    ext i; simp only [mem_subcodeSupport, Submodule.mem_map, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨_, ⟨y, hyD', rfl⟩, hyi⟩ ↦ ?_, fun ⟨a, ha, ⟨y, hyD', hya⟩, hai⟩ ↦ by
      subst hai; exact ⟨extS y, ⟨y, hyD', rfl⟩, by simpa [extS, extendByZeroLinear, ha] using hya⟩⟩
    by_cases hi : i ∈ S
    · exact ⟨i, hi, ⟨y, hyD', by simpa [extS, extendByZeroLinear, hi] using hyi⟩, rfl⟩
    · simp [extS, extendByZeroLinear, hi] at hyi
  have hle := generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim
  rwa [hsupp, Set.ncard_image_of_injective _ Subtype.val_injective, hcard'] at hle

/-- Any `j`-dimensional subcode `D ≤ C` supported inside `S` bounds
`TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j` above by `(subcodeSupport D).ncard`. -/
theorem generalizedHammingWeight_shorten_le_ncard_subcodeSupport
    {F ι : Type*} [Field F] {C D : LinearCode F ι} {S : Set ι} {j : ℕ}
    (hDC : D ≤ C) (hdim : Module.finrank F D = j) (hsupp : subcodeSupport D ⊆ S) :
    TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j ≤ (subcodeSupport D).ncard := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [TauCeti.generalizedHammingWeight_zero]; exact Nat.zero_le _
  · have : Module.Finite F D := Module.finite_of_finrank_pos (hdim.symm ▸ hjpos)
    let f : (ι → F) →ₗ[F] (↥S → F) := LinearMap.funLeft F F (Subtype.val : ↥S → ι)
    let D' : LinearCode F ↥S := D.map f
    have hD'C : D' ≤ TauCeti.shorten C S := fun _ ⟨x, hxD, hx⟩ ↦
      hx ▸ mem_shorten.mpr ⟨x, hDC hxD, subcodeSupport_subset_iff.mp hsupp x hxD, fun _ ↦ rfl⟩
    have hker : D ⊓ LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x ⟨hxD, hxker⟩ ↦
      (Submodule.mem_bot F).mpr <| funext fun i ↦ by
        by_cases hi : i ∈ S
        · exact congrFun (LinearMap.mem_ker.mp hxker) ⟨i, hi⟩
        · exact subcodeSupport_subset_iff.mp hsupp x hxD i hi
    have hsupp_eq : Subtype.val '' subcodeSupport D' = subcodeSupport D := by
      ext i; simp only [Set.mem_image, mem_subcodeSupport, Subtype.exists]
      refine ⟨fun ⟨_, _, ⟨y, hyD', hya⟩, hai⟩ ↦ ?_,
        fun ⟨x, hxD, hxi⟩ ↦ ⟨i, hsupp (mem_subcodeSupport.mpr ⟨x, hxD, hxi⟩),
          ⟨f x, Submodule.mem_map_of_mem hxD, hxi⟩, rfl⟩⟩
      rcases Submodule.mem_map.mp hyD' with ⟨x, hxD, rfl⟩; exact ⟨x, hxD, hai ▸ hya⟩
    have hle := generalizedHammingWeight_le_ncard_subcodeSupport hD'C
      ((finrank_map_eq_of_disjoint_ker f hker).trans hdim)
    rwa [← Set.ncard_image_of_injective _ Subtype.val_injective, hsupp_eq] at hle

/-- If a `j`-dimensional subcode `D ≤ C` attains `TauCeti.generalizedHammingWeight C j` and is
supported inside `S`, then shortening `C` to `S` preserves the `j`-th generalized Hamming weight. -/
theorem generalizedHammingWeight_shorten_eq_of_subcodeSupport_subset
    {F ι : Type*} [Field F] [Finite ι] {C D : LinearCode F ι} {S : Set ι} {j : ℕ}
    (hDC : D ≤ C) (hdim : Module.finrank F D = j)
    (hcard : (subcodeSupport D).ncard = TauCeti.generalizedHammingWeight C j)
    (hsupp : subcodeSupport D ⊆ S) :
    TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j =
      TauCeti.generalizedHammingWeight C j :=
  le_antisymm (hcard ▸ generalizedHammingWeight_shorten_le_ncard_subcodeSupport hDC hdim hsupp)
    (generalizedHammingWeight_le_generalizedHammingWeight_shorten
      (hdim ▸ finrank_le_finrank_shorten_of_subcodeSupport_subset hDC hsupp))

private lemma ghw_le_of_lift_subcode {F ι : Type*} [Field F] [Finite ι] {S : Set ι}
    {C' E : LinearCode F ↥S} {D : LinearCode F ι} {j : ℕ}
    (hEC' : E ≤ C') (hEdim : Module.finrank F E = j)
    (hlift : ∀ y ∈ E, ∃ x ∈ D, ∀ i : ↥S, x i.1 = y i) :
    TauCeti.generalizedHammingWeight C' j ≤ (subcodeSupport D).ncard := by
  have hsub : Subtype.val '' subcodeSupport E ⊆ subcodeSupport D := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨y, hyE, hyi⟩ := mem_subcodeSupport.mp hi
    obtain ⟨x, hxD, hxy⟩ := hlift y hyE
    exact mem_subcodeSupport.mpr ⟨x, hxD, (hxy i).symm ▸ hyi⟩
  have h1 := generalizedHammingWeight_le_ncard_subcodeSupport hEC' hEdim
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at h1
  exact h1.trans (Set.ncard_le_ncard hsub)

/-- Shortening `C` to `S` satisfies `d_j(shorten C S) ≤ d_{j + dim_F(puncture C Sᶜ)}(C)`
whenever `j + dim_F(puncture C Sᶜ) ≤ dim_F C`. -/
theorem generalizedHammingWeight_shorten_le
    {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) (S : Set ι) {j : ℕ}
    (hj : j + Module.finrank F (TauCeti.puncture C Sᶜ) ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j ≤
      TauCeti.generalizedHammingWeight C (j + Module.finrank F (TauCeti.puncture C Sᶜ)) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨D, hDC, hdim, hcard⟩ := exists_subcode_ncard_subcodeSupport_eq C hj
  have hpunc_le := Submodule.finrank_mono (TauCeti.puncture_mono hDC Sᶜ)
  have hrn := TauCeti.finrank_shorten_add_finrank_puncture_compl D S
  obtain ⟨E, hED, hEdim⟩ := exists_subcode_finrank_eq (TauCeti.shorten D S) (by omega : j ≤ _)
  exact (ghw_le_of_lift_subcode (hED.trans (TauCeti.shorten_mono hDC S)) hEdim fun y hyE ↦
    let ⟨x, hxD, _, hxy⟩ := mem_shorten.mp (hED hyE); ⟨x, hxD, hxy⟩).trans_eq hcard

/-- Cardinality form of the shortening GHW bound: `d_j(shorten C S) ≤ d_{j + |Sᶜ|}(C)`. -/
theorem generalizedHammingWeight_shorten_le_add_ncard_compl
    {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) (S : Set ι) {j : ℕ}
    (hj : j + Sᶜ.ncard ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight (TauCeti.shorten C S) j ≤
      TauCeti.generalizedHammingWeight C (j + Sᶜ.ncard) := by
  let _ := Fintype.ofFinite ι; classical
  set p := Module.finrank F (TauCeti.puncture C Sᶜ)
  have hp_le : p ≤ Sᶜ.ncard := by
    have h1 : p ≤ Module.finrank F (↥Sᶜ → F) := Submodule.finrank_le _
    rwa [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at h1
  have hbase := generalizedHammingWeight_shorten_le C S (by omega : j + p ≤ Module.finrank F C)
  rcases eq_or_lt_of_le hp_le with hpeq | hplt
  · simpa [p, hpeq] using hbase
  · exact hbase.trans (generalizedHammingWeight_strictMonoOn C (by omega) hj).le

/-- Puncturing `C` to `S` lowers the `j`-th generalized Hamming weight by at most `|Sᶜ|` whenever
`j ≤ Module.finrank F (TauCeti.puncture C S)`. -/
theorem generalizedHammingWeight_le_puncture_add_ncard_compl
    {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) (S : Set ι) {j : ℕ}
    (hj : j ≤ Module.finrank F (TauCeti.puncture C S)) :
    TauCeti.generalizedHammingWeight C j ≤
      TauCeti.generalizedHammingWeight (TauCeti.puncture C S) j + Sᶜ.ncard := by
  let _ := Fintype.ofFinite ι; classical
  obtain ⟨E, hEP, hEdim, hEcard⟩ :=
    exists_subcode_ncard_subcodeSupport_eq (TauCeti.puncture C S) hj
  let π : C →ₗ[F] (↥S → F) := (LinearMap.funLeft F F (Subtype.val : ↥S → ι)).domRestrict C
  have hrange : LinearMap.range π = TauCeti.puncture C S := by
    rw [TauCeti.puncture_def, LinearMap.range_domRestrict]
  let b := Module.finBasis F E
  choose x hx_eq using fun t : Fin (Module.finrank F E) ↦
    LinearMap.mem_range.mp (hrange ▸ hEP (b t).2)
  have hcomp : (⇑π ∘ x) = E.subtype ∘ b := funext hx_eq
  have hx_li := LinearIndependent.of_comp π
    (hcomp ▸ b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
  let D₀ := Submodule.span F (Set.range x); let D : LinearCode F ι := D₀.map C.subtype
  have hDdim : Module.finrank F D = j := by
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hx_li, Fintype.card_fin, hEdim]
  have hpuncD : D.map (LinearMap.funLeft F F (Subtype.val : ↥S → ι)) = E := by
    have hmap : D.map (LinearMap.funLeft F F (Subtype.val : ↥S → ι)) = D₀.map π := by
      dsimp [D, π]; rw [← Submodule.map_comp]; rfl
    rw [hmap, Submodule.map_span, ← Set.range_comp, hcomp, Set.range_comp,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hsupp : subcodeSupport D ⊆ (Subtype.val '' subcodeSupport E) ∪ Sᶜ := fun i hi ↦ by
    by_cases hiS : i ∈ S
    · rcases mem_subcodeSupport.mp hi with ⟨w, hwD, hwi⟩
      exact Or.inl ⟨⟨i, hiS⟩, mem_subcodeSupport.mpr ⟨LinearMap.funLeft F F Subtype.val w,
        hpuncD ▸ Submodule.mem_map_of_mem hwD, hwi⟩, rfl⟩
    · exact Or.inr hiS
  have hunion := Set.ncard_union_le (Subtype.val '' subcodeSupport E) Sᶜ
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hEcard] at hunion
  exact (generalizedHammingWeight_le_ncard_subcodeSupport
    (Submodule.map_subtype_le C D₀) hDdim).trans ((Set.ncard_le_ncard hsupp).trans hunion)

/-- Puncturing `C` to `S` lowers generalized Hamming weights by shifting the index by at most
`Module.finrank F (TauCeti.shorten C Sᶜ)`. -/
theorem generalizedHammingWeight_puncture_sub_le
    {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) (S : Set ι) {j : ℕ}
    (hj : j ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight (TauCeti.puncture C S)
        (j - Module.finrank F (TauCeti.shorten C Sᶜ)) ≤
      TauCeti.generalizedHammingWeight C j := by
  let _ := Fintype.ofFinite ι
  let m := Module.finrank F (TauCeti.shorten C Sᶜ)
  rcases le_or_gt j m with hjm | hmj
  · rw [Nat.sub_eq_zero_of_le hjm, generalizedHammingWeight_zero]; exact Nat.zero_le _
  · obtain ⟨D, hDC, hdim, hcard⟩ := exists_subcode_ncard_subcodeSupport_eq C hj
    have hsh_le := Submodule.finrank_mono (TauCeti.shorten_mono hDC Sᶜ)
    have hrn := TauCeti.finrank_puncture_add_finrank_shorten_compl D S
    obtain ⟨E, hED, hEdim⟩ :=
      exists_subcode_finrank_eq (TauCeti.puncture D S) (by omega : j - m ≤ _)
    exact (ghw_le_of_lift_subcode (hED.trans (TauCeti.puncture_mono hDC S)) hEdim fun y hyE ↦
      mem_puncture.mp (hED hyE)).trans_eq hcard

/-- If `TauCeti.shorten C Sᶜ = ⊥`, then `d_j(puncture C S) ≤ d_j(C)` for `j ≤ dim_F C`. -/
theorem generalizedHammingWeight_puncture_le_of_shorten_compl_eq_bot
    {F ι : Type*} [Field F] [Finite ι] {C : LinearCode F ι} {S : Set ι} {j : ℕ}
    (hsh : TauCeti.shorten C Sᶜ = ⊥) (hj : j ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight (TauCeti.puncture C S) j ≤
      TauCeti.generalizedHammingWeight C j := by
  have hm := generalizedHammingWeight_puncture_sub_le C S hj
  rwa [hsh, finrank_bot, Nat.sub_zero] at hm

/-- If fewer than `d_min(C)` coordinates are deleted outside `S`, then puncturing `C` to `S`
cannot increase `d_j` (`j ≤ dim_F C`). -/
theorem generalizedHammingWeight_puncture_le_of_ncard_compl_lt
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {S : Set ι}
    {j : ℕ} (hlt : Sᶜ.ncard < (C : Set (ι → F)).hammingMinDist)
    (hj : j ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight (TauCeti.puncture C S) j ≤
      TauCeti.generalizedHammingWeight C j := by
  refine generalizedHammingWeight_puncture_le_of_shorten_compl_eq_bot ?_ hj
  rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]; by_contra hy0
  rcases mem_shorten.mp hy with ⟨x, hxC, hx0, hxy⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ hy0 (by ext a; simpa [h0] using (hxy a).symm)
  have hx_supp : Function.support x ⊆ Sᶜ := fun i hi ↦ by by_contra hiSc; exact hi (hx0 i hiSc)
  have hwt_le := hammingNorm_eq_ncard_support x ▸ Set.ncard_le_ncard hx_supp
  have hd_le := Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx_ne; omega

end ReindexShortenPuncture

/-! ### Hao--Chen generalized Hamming weight lower bound for LRCs -/

section HaoChenBound

private def codeRestrictLinearMap {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Finset ι) : C →ₗ[F] (S → F) where
  toFun x j := x.1 j.1; map_add' _ _ := rfl; map_smul' _ _ := rfl

private noncomputable def projRank {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Finset ι) : ℕ :=
  Module.finrank F (LinearMap.range (codeRestrictLinearMap C S))

private lemma projRank_eq_finrank_puncture {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Finset ι) : projRank C S = Module.finrank F (TauCeti.puncture C (S : Set ι)) := by
  dsimp [projRank]; rw [TauCeti.puncture_def, ← LinearMap.range_domRestrict]; rfl

private def dropCoordRes {F ι : Type*} [Field F] [DecidableEq ι]
    (C : LinearCode F ι) (S : Finset ι) (a : ι) :
    LinearMap.range (codeRestrictLinearMap C (insert a S)) →ₗ[F]
      LinearMap.range (codeRestrictLinearMap C S) where
  toFun w := ⟨fun j ↦ w.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩,
    let ⟨x, hx⟩ := w.2; ⟨x, funext fun j ↦ congrFun hx ⟨j.1, Finset.mem_insert_of_mem j.2⟩⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma dropCoordRes_surjective {F ι : Type*} [Field F] [DecidableEq ι]
    (C : LinearCode F ι) (S : Finset ι) (a : ι) :
    Function.Surjective (dropCoordRes C S a) := fun ⟨_, x, rfl⟩ ↦
  ⟨⟨codeRestrictLinearMap C (insert a S) x, x, rfl⟩, rfl⟩

private lemma projRank_insert_le {F ι : Type*} [Field F] [DecidableEq ι]
    (C : LinearCode F ι) (S : Finset ι) (a : ι) :
    projRank C (insert a S) ≤ projRank C S + 1 := by
  let res := dropCoordRes C S a
  have hrr := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr (dropCoordRes_surjective C S a), finrank_top] at hrr
  let ev : LinearMap.ker res →ₗ[F] F :=
    { toFun := fun z ↦ z.1.1 ⟨a, Finset.mem_insert_self a S⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : Module.finrank F (LinearMap.ker res) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := ev) fun z₁ z₂ hz ↦ by
      ext ⟨j, hj⟩; rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hz
      · exact (congrFun (congrArg Subtype.val z₁.2) ⟨j, hjS⟩).trans
          (congrFun (congrArg Subtype.val z₂.2) ⟨j, hjS⟩).symm
  dsimp [projRank] at *; omega

private lemma projRank_union_le_add_card {F ι : Type*} [Field F] [DecidableEq ι]
    (C : LinearCode F ι) (S A : Finset ι) :
    projRank C (S ∪ A) ≤ projRank C S + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B haB ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem haB]
    exact (projRank_insert_le C (S ∪ B) a).trans (by omega)

private lemma projRank_insert_eq_of_repair {F ι : Type*} [Field F] [DecidableEq ι]
    (C : LinearCode F ι) {T I : Finset ι} {i : ι} (hIT : I ⊆ T)
    (hrep : ∀ x ∈ C, (∀ j ∈ I, x j = 0) → x i = 0) :
    projRank C (insert i T) = projRank C T := by
  refine (LinearEquiv.ofBijective (dropCoordRes C T i)
    ⟨fun w₁ w₂ hw ↦ ?_, dropCoordRes_surjective C T i⟩).finrank_eq
  obtain ⟨x₁, hx₁⟩ := w₁.2; obtain ⟨x₂, hx₂⟩ := w₂.2
  have hi0 := hrep _ (C.sub_mem x₁.2 x₂.2) fun j hj ↦ sub_eq_zero.mpr <|
    (congrFun hx₁ ⟨j, Finset.mem_insert_of_mem (hIT hj)⟩).trans <|
      (congrFun (congrArg Subtype.val hw) ⟨j, hIT hj⟩).trans
        (congrFun hx₂ ⟨j, Finset.mem_insert_of_mem (hIT hj)⟩).symm
  ext ⟨j, hj⟩; rcases Finset.mem_insert.mp hj with rfl | hjT
  · exact (congrFun hx₁ ⟨j, hj⟩).symm.trans ((sub_eq_zero.mp hi0).trans (congrFun hx₂ ⟨j, hj⟩))
  · exact congrFun (congrArg Subtype.val hw) ⟨j, hjT⟩

private lemma exists_insert_projRank_eq_succ {F ι : Type*} [Field F] [DecidableEq ι]
    (C : LinearCode F ι) {S : Finset ι} (hS : projRank C S < Module.finrank F C) :
    ∃ i ∉ S, projRank C (insert i S) = projRank C S + 1 := by
  by_contra hnone; push Not at hnone
  have hinj : Function.Injective (codeRestrictLinearMap C S) := fun x y hxy ↦ by
    ext i; by_cases hiS : i ∈ S
    · exact congrFun hxy ⟨i, hiS⟩
    · have hle : projRank C (insert i S) ≤ projRank C S := by
        have := projRank_insert_le C S i; have := hnone i hiS; omega
      let res := dropCoordRes C S i
      have hrr := LinearMap.finrank_range_add_finrank_ker res
      rw [LinearMap.range_eq_top.mpr (dropCoordRes_surjective C S i), finrank_top] at hrr
      have hker0 : Module.finrank F (LinearMap.ker res) = 0 := by dsimp [projRank] at hle; omega
      have hd_ker : (⟨codeRestrictLinearMap C (insert i S) (x - y), x - y, rfl⟩ :
          LinearMap.range (codeRestrictLinearMap C (insert i S))) ∈ LinearMap.ker res := by
        ext ⟨j, hj⟩; exact sub_eq_zero.mpr (congrFun hxy ⟨j, hj⟩)
      rw [Submodule.finrank_eq_zero.mp hker0, Submodule.mem_bot] at hd_ker
      exact sub_eq_zero.mp (congrFun (congrArg Subtype.val hd_ker) ⟨i, Finset.mem_insert_self i S⟩)
  have heq : projRank C S = Module.finrank F C := LinearMap.finrank_range_of_inj hinj; omega

/-- **Hao--Chen Generalized Hamming Weight Lower Bound for Linear LRCs**: for any nonzero
linear code `C : LinearCode F ι` with locality `r ≥ 1` and any `1 ≤ j ≤ Module.finrank F C`,
$d_{\min}(C) + j - 1 + \lfloor (j - 1) / r \rfloor \le d_j(C)$. -/
theorem generalizedHammingWeight_ge_of_hasLocality
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r j : ℕ}
    (hC : C ≠ ⊥) (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r)
    (hj1 : 1 ≤ j) (hj : j ≤ Module.finrank F C) :
    (C : Set (ι → F)).hammingMinDist + j - 1 + (j - 1) / r ≤
      TauCeti.generalizedHammingWeight C j := by
  classical
  set k := Module.finrank F C
  obtain ⟨D, hDC, hDdim, hDsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hj
  let S_D : Finset ι := (subcodeSupport D).toFinset; let T : Finset ι := S_Dᶜ
  have hSD_card : S_D.card = TauCeti.generalizedHammingWeight C j := by
    rw [← Set.ncard_eq_toFinset_card' (subcodeSupport D), hDsupp]
  have hT_card : T.card = Fintype.card ι - S_D.card := Finset.card_compl S_D
  have hT_rk : projRank C T ≤ k - j := by
    have hrn := TauCeti.finrank_puncture_add_finrank_shorten_compl C (T : Set ι)
    have hTcompl : (T : Set ι)ᶜ = (S_D : Set ι) := by ext i; simp [T]
    have hsh := finrank_le_finrank_shorten_of_subcodeSupport_subset hDC
      (fun i hi ↦ by simp [S_D, hi] : subcodeSupport D ⊆ (S_D : Set ι))
    rw [hTcompl] at hrn; rw [projRank_eq_finrank_puncture]; omega
  set t := (j - 1) / r
  have htr : t * r ≤ j - 1 := mul_comm t r ▸ Nat.mul_div_le (j - 1) r
  have hloc0 := (LinearCode.hasLocality_iff_forall_eq_zero C r).mp hloc
  have hphase1 : ∀ m ≤ t, ∃ U : Finset ι,
      projRank C U ≤ (k - j) + m * r ∧ T.card + projRank C U + m ≤ U.card + (k - j) := by
    intro m hm; induction m with
    | zero => exact ⟨T, by simpa using hT_rk, by omega⟩
    | succ m ih =>
      obtain ⟨U, hU_rk, hU_card⟩ := ih (by omega)
      have hm1_tr := Nat.mul_le_mul_right r hm; have hmul : m * r + r = (m + 1) * r := by ring
      obtain ⟨i, hiU, _⟩ := exists_insert_projRank_eq_succ C (by omega : projRank C U < k)
      obtain ⟨I, hiI, hIcard, hrep⟩ := hloc0 i
      let A := I \ U; let U' := insert i (U ∪ A)
      have hiUA : i ∉ U ∪ A := fun h ↦
        (Finset.mem_union.mp h).elim hiU (fun h' ↦ hiI (Finset.mem_sdiff.mp h').1)
      have hcardU' : U'.card = U.card + 1 + A.card := by
        rw [Finset.card_insert_of_notMem hiUA,
          Finset.card_union_of_disjoint disjoint_sdiff_self_right]; omega
      have hA_le : A.card ≤ r := (Finset.card_le_card (Finset.sdiff_subset : A ⊆ I)).trans hIcard
      have hIU : I ⊆ U ∪ A := fun l hl ↦ by by_cases hlU : l ∈ U <;> simp [A, hl, hlU]
      have hrk_b : projRank C U' ≤ projRank C U + A.card :=
        (projRank_insert_eq_of_repair C hIU hrep).symm ▸ projRank_union_le_add_card C U A
      exact ⟨U', by omega, by omega⟩
  obtain ⟨U₀, hU₀_rk, hU₀_card⟩ := hphase1 t le_rfl
  have hphase2 : ∀ d : ℕ, ∀ U : Finset ι, projRank C U + d = k - 1 →
      T.card + projRank C U + t ≤ U.card + (k - j) →
      ∃ V : Finset ι, projRank C V = k - 1 ∧ T.card + (k - 1) + t ≤ V.card + (k - j) := by
    intro d; induction d with
    | zero => intro U hd hcard; exact ⟨U, by omega, by omega⟩
    | succ d ih =>
      intro U hd hcard
      obtain ⟨l, hlU, hlrk⟩ := exists_insert_projRank_eq_succ C (show projRank C U < k by omega)
      have hcard' := Finset.card_insert_of_notMem hlU
      exact ih (insert l U) (by rw [hlrk]; omega) (by rw [hlrk, hcard']; omega)
  obtain ⟨V, hV_rk, hV_card⟩ := hphase2 (k - 1 - projRank C U₀) U₀ (by omega) hU₀_card
  have hrr := LinearMap.finrank_range_add_finrank_ker (codeRestrictLinearMap C V)
  change projRank C V + Module.finrank F (LinearMap.ker (codeRestrictLinearMap C V)) = k at hrr
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h ↦ by rw [h, finrank_bot] at hrr; omega : LinearMap.ker (codeRestrictLinearMap C V) ≠ ⊥)
  have hwt : hammingNorm (x : ι → F) ≤ Fintype.card ι - V.card :=
    (Finset.card_le_card fun l hl ↦ by
      rw [Finset.mem_filter] at hl; rw [Finset.mem_compl]
      exact fun hlV ↦ hl.2 (congrFun hx_ker ⟨l, hlV⟩)).trans_eq (Finset.card_compl V)
  have hd_le := Set.hammingMinDist_le_hammingNorm C.zero_mem x.2 (fun h ↦ hx_ne (Subtype.ext h))
  have hV_le := Finset.card_le_univ V; have hSD_le := Finset.card_le_univ S_D
  obtain ⟨w, hwC, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hd_pos := Set.hammingMinDist_pos_iff.mpr ⟨0, C.zero_mem, w, hwC, hw0.symm⟩
  omega

/-- Exact integer ceiling identity: `⌈(A * r - j + 1) / r⌉ = A - ⌊(j - 1) / r⌋`. -/
theorem ceil_mul_sub_add_one_div_eq (A : ℤ) {j r : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r) :
    ⌈((A : ℚ) * (r : ℚ) - (j : ℚ) + 1) / (r : ℚ)⌉ = A - (((j - 1) / r : ℕ) : ℤ) := by
  set m : ℕ := (j - 1) / r
  have hrQ : (0 : ℚ) < (r : ℚ) := by positivity
  have hj1 : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by zify [hj]
  have hmul_leQ : (m : ℚ) * (r : ℚ) ≤ (j : ℚ) - 1 := by
    rw [← hj1]; exact_mod_cast (mul_comm m r ▸ Nat.mul_div_le (j - 1) r)
  have hlt_mulQ : (j : ℚ) - 1 < ((m : ℚ) + 1) * (r : ℚ) := by
    rw [← hj1]; exact_mod_cast (mul_comm (m + 1) r ▸ Nat.lt_mul_div_succ (j - 1) hr)
  rw [Int.ceil_eq_iff, lt_div_iff₀ hrQ, div_le_iff₀ hrQ]; constructor <;> · push_cast; linarith

/-- Specialization of the Hao--Chen GHW lower bound to Singleton-optimal LRCs:
$n - k - \lceil k / r \rceil + 2 + j - 1 + \lfloor (j - 1) / r \rfloor \le d_j(C)$. -/
theorem generalizedHammingWeight_ge_of_isOptimalLRC
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r j : ℕ}
    (hopt : IsOptimalLRC C r) (hj1 : 1 ≤ j) (hj : j ≤ Module.finrank F C) :
    (Fintype.card ι : ℤ) - Module.finrank F C -
        ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ + 2 + j - 1 + ((j - 1 : ℕ) / r : ℕ) ≤
      (TauCeti.generalizedHammingWeight C j : ℤ) := by
  have hmain := generalizedHammingWeight_ge_of_hasLocality
    hopt.ne_bot hopt.one_le_locality hopt.hasLocality hj1 hj
  have hd := (isOptimalLRC_iff_int_eq.mp hopt).2.2.2; omega

/-- Nested-ceiling form of the Hao--Chen GHW lower bound for Singleton-optimal LRCs:
$n - k - \lceil (\lceil k / r \rceil r - j + 1) / r \rceil + j + 1 \le d_j(C)$. -/
theorem generalizedHammingWeight_ge_of_isOptimalLRC_ceil
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r j : ℕ}
    (hopt : IsOptimalLRC C r) (hj1 : 1 ≤ j) (hj : j ≤ Module.finrank F C) :
    (Fintype.card ι : ℤ) - Module.finrank F C -
        ⌈(⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ * (r : ℚ) - j + 1) / r⌉ + j + 1 ≤
      (TauCeti.generalizedHammingWeight C j : ℤ) := by
  have hmain := generalizedHammingWeight_ge_of_isOptimalLRC hopt hj1 hj
  rw [ceil_mul_sub_add_one_div_eq ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉
    hj1 hopt.one_le_locality]; omega

end HaoChenBound

/-! ### Bridge from `(r, 2)_a` all-symbol locality -/

section AllSymbolLocalityBridge

/-- Every linear code with `(r, 2)_a` all-symbol locality satisfies `HasLocality (C : Set _) r`. -/
theorem hasLocality_of_hasAllSymbolLocality
    {F ι : Type*} [Field F] [DecidableEq F] {C : LinearCode F ι} {r : ℕ}
    (hloc : HasAllSymbolLocality C r 2) : HasLocality (C : Set (ι → F)) r := by
  classical
  rw [LinearCode.hasLocality_iff_forall_eq_zero]; intro i
  obtain ⟨S, hiS, hScard, hdist⟩ := hasCoordLocality_iff.mp ((hasAllSymbolLocality_iff.mp hloc) i)
  refine ⟨S.erase i, Finset.notMem_erase i S, ?_, fun x hxC hx0 ↦ ?_⟩
  · have h1 := Finset.card_erase_add_one hiS; omega
  · by_contra hxi
    let y : ↥(S : Set ι) → F := (S : Set ι).domRestrict x
    have hy_wt : hammingNorm y ≤ 1 := (Finset.card_le_card
      (t := ({⟨i, hiS⟩} : Finset ↥(S : Set ι))) fun a ha ↦ by
        rw [Finset.mem_filter] at ha; rw [Finset.mem_singleton]
        ext; by_contra hai; exact ha.2 (hx0 a.1 (Finset.mem_erase.mpr ⟨hai, a.2⟩))).trans (by simp)
    have hle := Set.hammingMinDist_le_hammingNorm (TauCeti.puncture C (S : Set ι)).zero_mem
      (mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩ : y ∈ TauCeti.puncture C (S : Set ι))
      (fun h0 ↦ hxi (congrFun h0 ⟨i, hiS⟩))
    omega

private lemma one_le_locality_of_hasAllSymbolLocality
    {F ι : Type*} [Field F] [DecidableEq F] {C : LinearCode F ι} {r : ℕ}
    (hC : C ≠ ⊥) (hloc : HasAllSymbolLocality C r 2) : 1 ≤ r := by
  obtain ⟨x, -, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨i, -⟩ := Function.ne_iff.mp hx0
  obtain ⟨S, _, hScard, hdist⟩ := hasCoordLocality_iff.mp ((hasAllSymbolLocality_iff.mp hloc) i)
  have hle := by simpa [Fintype.card_coe] using
    (Set.hammingMinDist_le_card (C := (TauCeti.puncture C (S : Set ι) : Set (↥(S : Set ι) → F))))
  omega

/-- Every optimal `(r, 2)_a` all-symbol locally repairable code satisfies `IsOptimalLRC C r`. -/
theorem isOptimalLRC_of_isOptimalAllSymbolLocalCode
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r : ℕ}
    (hopt : IsOptimalAllSymbolLocalCode C r 2) : IsOptimalLRC C r := by
  rcases isOptimalAllSymbolLocalCode_iff.mp hopt with ⟨hC, hloc2, hdist_eq⟩
  have hr := one_le_locality_of_hasAllSymbolLocality hC hloc2
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hinfo := hammingMinDist_le_localityBound_of_hasInfoLocality hC hr (by decide)
    hloc2.hasInfoLocality
  have hdist_eq' := hdist_eq.trans (localityBound_two_eq _ _ _ hk1 hr (by simpa using hinfo.1))
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hc_pos : 1 ≤ ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq _ hr]; exact Nat.div_pos (by omega) (by omega)
  refine ⟨hC, hr, hasLocality_of_hasAllSymbolLocality hloc2, ?_⟩; omega

/-- Hao--Chen GHW lower bound for nonzero linear codes with `(r, 2)_a` all-symbol locality. -/
theorem generalizedHammingWeight_ge_of_hasAllSymbolLocality
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r j : ℕ}
    (hC : C ≠ ⊥) (hloc : HasAllSymbolLocality C r 2)
    (hj1 : 1 ≤ j) (hj : j ≤ Module.finrank F C) :
    (C : Set (ι → F)).hammingMinDist + j - 1 + (j - 1) / r ≤
      TauCeti.generalizedHammingWeight C j :=
  generalizedHammingWeight_ge_of_hasLocality hC
    (one_le_locality_of_hasAllSymbolLocality hC hloc)
    (hasLocality_of_hasAllSymbolLocality hloc) hj1 hj

/-- Hao--Chen GHW lower bound for optimal `(r, 2)_a` all-symbol locally repairable codes. -/
theorem generalizedHammingWeight_ge_of_isOptimalAllSymbolLocalCode
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r j : ℕ}
    (hopt : IsOptimalAllSymbolLocalCode C r 2) (hj1 : 1 ≤ j) (hj : j ≤ Module.finrank F C) :
    (Fintype.card ι : ℤ) - Module.finrank F C -
        ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ + 2 + j - 1 + ((j - 1 : ℕ) / r : ℕ) ≤
      (TauCeti.generalizedHammingWeight C j : ℤ) :=
  generalizedHammingWeight_ge_of_isOptimalLRC
    (isOptimalLRC_of_isOptimalAllSymbolLocalCode hopt) hj1 hj

/-- Nested-ceiling Hao--Chen GHW lower bound for optimal `(r, 2)_a` all-symbol LRCs. -/
theorem generalizedHammingWeight_ge_of_isOptimalAllSymbolLocalCode_ceil
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {r j : ℕ}
    (hopt : IsOptimalAllSymbolLocalCode C r 2) (hj1 : 1 ≤ j) (hj : j ≤ Module.finrank F C) :
    (Fintype.card ι : ℤ) - Module.finrank F C -
        ⌈(⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ * (r : ℚ) - j + 1) / r⌉ + j + 1 ≤
      (TauCeti.generalizedHammingWeight C j : ℤ) :=
  generalizedHammingWeight_ge_of_isOptimalLRC_ceil
    (isOptimalLRC_of_isOptimalAllSymbolLocalCode hopt) hj1 hj

end AllSymbolLocalityBridge

end InformationTheory
