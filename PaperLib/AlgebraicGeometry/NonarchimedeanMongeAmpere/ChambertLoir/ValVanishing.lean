module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValPositivity

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NoetherianSpace
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Krull-Dimension Vanishing and Multilinearity for `valSnapperSheaf`

Proves, under standard Lean axioms, the dimension vanishing theorem
`valSnapperSheaf_eq_zero_of_dim_lt` by
induction on `n` using finite-field-safe hyperplane cutting (`ValPositivity`) on the Noetherian
special fiber `𝒳_s`, followed by tensor-invariance `valSnapperSheaf_tensor_invertible_eq` and
full multilinearity in every invertible-sheaf slot (`valSnapperSheaf_update_tensorProduct`,
`valSnapperSheaf_update_dual`, `valSnapperSheaf_update_trivial`, `valSnapperSheaf_update_npow`). -/

public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open scoped BigOperators

namespace AlgebraicGeometry.ValVanishing

section TopologicalDimReduction

private lemma noetherianSpace_specialFiber (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)] :
    NoetherianSpace (specialFiber (NormedField.valuationSubring K) 𝒳) := by
  let R := NormedField.valuationSubring K
  let iκ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have hpb := IsPullback.of_hasPullback (𝒳 ↘ Spec (.of R)) iκ
  have _ : IsProper (specialFiberSnd R 𝒳) :=
    MorphismProperty.of_isPullback hpb ‹IsProper (𝒳 ↘ Spec (.of R))›
  have _ : IsNoetherian (specialFiber R 𝒳) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (specialFiberSnd R 𝒳)
  exact inferInstance

private lemma exists_finset_avoiding_irreducibleComponents (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    (Z : Closeds (specialFiber (NormedField.valuationSubring K) 𝒳)) :
    ∃ S_pt : Finset 𝒳,
      ∀ C ∈ irreducibleComponents
          (Z : Set (specialFiber (NormedField.valuationSubring K) 𝒳)),
        ∃ z ∈ C, specialFiberFst (NormedField.valuationSubring K) 𝒳 z.1 ∈ S_pt := by
  classical
  let R := NormedField.valuationSubring K
  have _ : NoetherianSpace (specialFiber R 𝒳) := noetherianSpace_specialFiber K 𝒳
  have _ : NoetherianSpace (Z : Set (specialFiber R 𝒳)) := inferInstance
  let hfin := NoetherianSpace.finite_irreducibleComponents (α := (Z : Set (specialFiber R 𝒳)))
  let pt : hfin.toFinset → (Z : Set (specialFiber R 𝒳)) := fun C ↦
    ((hfin.mem_toFinset.mp C.2).1.nonempty).some
  have hpt_mem : ∀ C : hfin.toFinset, pt C ∈ C.1 := fun C ↦
    ((hfin.mem_toFinset.mp C.2).1.nonempty).some_mem
  refine ⟨hfin.toFinset.attach.image fun C ↦ specialFiberFst R 𝒳 (pt C).1, fun C hC ↦ ?_⟩
  let C' : hfin.toFinset := ⟨C, hfin.mem_toFinset.mpr hC⟩
  exact ⟨pt C', hpt_mem C', Finset.mem_image_of_mem _ (Finset.mem_attach _ C')⟩

private lemma withBot_lt_succ_iff_le {a : WithBot ℕ∞} {n : ℕ} :
    a < ((n + 1 : ℕ) : WithBot ℕ∞) ↔ a ≤ (n : WithBot ℕ∞) := by
  cases a with
  | bot => simp
  | coe x =>
    cases x with
    | top =>
      exact iff_of_false
        (not_lt_of_ge (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (n + 1))).le)
        (fun h ↦ ENat.natCast_ne_top n (top_le_iff.mp (WithBot.coe_le_coe.mp h)))
    | coe m =>
      change ((m : ℕ∞) : WithBot ℕ∞) < (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ↔
        ((m : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞)
      rw [WithBot.coe_lt_coe, WithBot.coe_le_coe, Nat.cast_lt, Nat.cast_le]
      omega

private lemma topologicalKrullDim_lt_of_closed_miss_irreducibleComponents
    {T : Type*} [TopologicalSpace T] {Z Z' : Closeds T} (hZ' : Z' ≤ Z) {n : ℕ}
    (hn : topologicalKrullDim (Z : Set T) ≤ (n : WithBot ℕ∞))
    (hmiss : ∀ C ∈ irreducibleComponents (Z : Set T), ∃ z ∈ C, z.1 ∉ (Z' : Set T)) :
    topologicalKrullDim (Z' : Set T) < (n : WithBot ℕ∞) := by
  let ι : ↥(Z' : Set T) → ↥(Z : Set T) := Set.inclusion hZ'
  have hι_cont : Continuous ι := continuous_inclusion hZ'
  have hι_inj : Function.Injective ι := Set.inclusion_injective hZ'
  have hmap_closed (P : IrreducibleCloseds ↥(Z' : Set T)) :
      IsClosed (ι '' (P : Set ↥(Z' : Set T))) := by
    have hP_T : IsClosed ((Subtype.val : ↥(Z' : Set T) → T) '' (P : Set ↥(Z' : Set T))) :=
      Z'.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ P.isClosed
    have himg_eq :
        ι '' (P : Set ↥(Z' : Set T)) =
          (Subtype.val : ↥(Z : Set T) → T) ⁻¹'
            ((Subtype.val : ↥(Z' : Set T) → T) '' (P : Set ↥(Z' : Set T))) := by
      ext ⟨z, hzZ⟩
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨w, hwZ', hwP, hzw⟩
        have hzw' : w = z := congrArg Subtype.val hzw
        exact ⟨w, hwZ', hwP, hzw'⟩
      · rintro ⟨w, hwZ', hwP, rfl⟩
        exact ⟨w, hwZ', hwP, rfl⟩
    rw [himg_eq]
    exact hP_T.preimage continuous_subtype_val
  let mapIrred :
      IrreducibleCloseds ↥(Z' : Set T) → IrreducibleCloseds ↥(Z : Set T) := fun P ↦
    ⟨ι '' (P : Set ↥(Z' : Set T)),
      P.isIrreducible.image ι hι_cont.continuousOn, hmap_closed P⟩
  have hmap_strictMono : StrictMono mapIrred := fun P₁ P₂ hlt ↦ by
    change ι '' (P₁ : Set ↥(Z' : Set T)) ⊂ ι '' (P₂ : Set ↥(Z' : Set T))
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨Set.image_mono hlt.le, fun heq ↦ hlt.ne ?_⟩
    exact SetLike.coe_set_eq.mp (Set.image_injective.mpr hι_inj heq)
  by_cases hne : Nonempty (LTSeries (IrreducibleCloseds ↥(Z' : Set T)))
  · have hlen_lt : ∀ c : LTSeries (IrreducibleCloseds ↥(Z' : Set T)), c.length + 1 ≤ n := by
      intro c
      let P_last := mapIrred (c (Fin.last c.length))
      obtain ⟨C, hC, hsubC⟩ :=
        exists_mem_irreducibleComponents_subset_of_isIrreducible
          (P_last : Set ↥(Z : Set T)) P_last.isIrreducible
      let C' : IrreducibleCloseds ↥(Z : Set T) :=
        ⟨C, hC.1, isClosed_of_mem_irreducibleComponents C hC⟩
      have hP_lt_C : P_last < C' := by
        refine lt_of_le_of_ne hsubC fun heq ↦ ?_
        obtain ⟨z, hzC, hz_not⟩ := hmiss C hC
        have hzP : z ∈ (P_last : Set ↥(Z : Set T)) := heq ▸ hzC
        obtain ⟨w, _, rfl⟩ := hzP
        exact hz_not w.2
      let c' : LTSeries (IrreducibleCloseds ↥(Z : Set T)) :=
        { length := c.length + 1
          toFun := fun i ↦
            if h : (i : ℕ) ≤ c.length then mapIrred (c ⟨i, Nat.lt_succ_of_le h⟩) else C'
          step := fun i ↦ by
            have hi : (i.castSucc : ℕ) ≤ c.length := Nat.le_of_lt_succ i.isLt
            change (if h : (i.castSucc : ℕ) ≤ c.length
                then mapIrred (c ⟨i.castSucc, Nat.lt_succ_of_le h⟩) else C') <
              (if h : (i.succ : ℕ) ≤ c.length
                then mapIrred (c ⟨i.succ, Nat.lt_succ_of_le h⟩) else C')
            by_cases hi1 : (i.succ : ℕ) ≤ c.length
            · simp only [hi, hi1, ↓reduceDIte]
              exact hmap_strictMono (c.strictMono (by simp [Fin.lt_def]))
            · simp only [hi, hi1, ↓reduceDIte]
              have heq_len : (i : ℕ) = c.length := by
                have hlt := i.isLt
                have hns : ¬(i : ℕ) + 1 ≤ c.length := hi1
                omega
              have hfin : (⟨(i.castSucc : ℕ), Nat.lt_succ_of_le hi⟩ : Fin (c.length + 1)) =
                  Fin.last c.length := by
                ext; simp [heq_len]
              rw [hfin]
              exact hP_lt_C }
      have hc'_le : ((c.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (Z : Set T) :=
        Order.LTSeries.length_le_krullDim c'
      have hle_n : ((c.length + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
        hc'_le.trans hn
      exact_mod_cast hle_n
    cases n with
    | zero =>
      exfalso
      obtain ⟨c⟩ := hne
      have h0 := hlen_lt c
      omega
    | succ m =>
      have hdim_le_m : topologicalKrullDim (Z' : Set T) ≤ (m : WithBot ℕ∞) := by
        change Order.krullDim (IrreducibleCloseds ↥(Z' : Set T)) ≤ (m : WithBot ℕ∞)
        rw [Order.krullDim, iSup_le_iff]
        intro c
        have h1 := hlen_lt c
        have hc : c.length ≤ m := by omega
        exact_mod_cast hc
      exact lt_of_le_of_lt hdim_le_m (by exact_mod_cast Nat.lt_succ_self m)
  · rw [not_nonempty_iff] at hne
    change Order.krullDim (IrreducibleCloseds ↥(Z' : Set T)) < (n : WithBot ℕ∞)
    rw [Order.krullDim, iSup_of_empty]
    exact WithBot.bot_lt_coe (n : ℕ∞)

end TopologicalDimReduction

section VanishingAndMultilinearity

private lemma isZero_of_forall_subsingleton_stalk_v {Y : Scheme.{u}} (F : Y.Modules)
    (h : ∀ x : Y, Subsingleton (F.presheaf.stalk x)) : IsZero F := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    U s 0 fun x hx ↦ ?_
  have _ := h x
  exact Subsingleton.elim _ _

private lemma shortExact_kernel_factorThruImage_v {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) :
    (ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) (by
      rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac,
        kernel.condition, Limits.zero_comp])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {T} k hk ↦ kernel.lift φ k (by rw [← Abelian.image.fac φ, ← Category.assoc, hk,
      Limits.zero_comp]))
    (fun k hk ↦ kernel.lift_ι _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_mono (kernel.ι φ), hm, kernel.lift_ι]))

private lemma shortExact_image_cokernel_v {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) :
    (ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (by
      rw [← cancel_epi (Abelian.factorThruImage φ), ← Category.assoc, Abelian.image.fac,
        cokernel.condition, Limits.comp_zero])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun {T} k hk ↦ cokernel.desc φ k (by rw [← Abelian.image.fac φ, Category.assoc, hk,
      Limits.comp_zero]))
    (fun k hk ↦ cokernel.π_desc _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]))

private lemma isCoherent_image_v {Y : Scheme.{u}} {A B : Y.Modules}
    (φ : A ⟶ B) [(cokernel (kernel.ι φ)).IsCoherent] : (Abelian.image φ).IsCoherent :=
  Scheme.Modules.IsCoherent.of_iso (asIso (Abelian.coimageImageComparison φ))

private lemma isBaseTorsion_sub_mono {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f]
    (ht : IsBaseTorsion R 𝒳 B) : IsBaseTorsion R 𝒳 A := by
  obtain ⟨r, hr0, hr⟩ := ht
  refine ⟨r, hr0, (cancel_mono f).mp ?_⟩
  rw [Scheme.Modules.globalSectionsSmul_naturality, hr, Limits.comp_zero, Limits.zero_comp]

private lemma isBaseTorsion_quot_epi {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {A B : 𝒳.Modules} (g : A ⟶ B) [Epi g]
    (ht : IsBaseTorsion R 𝒳 A) : IsBaseTorsion R 𝒳 B := by
  obtain ⟨r, hr0, hr⟩ := ht
  refine ⟨r, hr0, (cancel_epi g).mp ?_⟩
  rw [← Scheme.Modules.globalSectionsSmul_naturality, hr, Limits.comp_zero, Limits.zero_comp]

private lemma specialFiberSupport_mono_le {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))]
    {A B : 𝒳.Modules} [A.IsCoherent] [B.IsCoherent] (f : A ⟶ B) [Mono f] :
    specialFiberSupport R A ≤ specialFiberSupport R B := fun _ hz ↦
  supportSet_subset_of_mono f hz

private lemma specialFiberSupport_epi_le {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))]
    {A B : 𝒳.Modules} [A.IsCoherent] [B.IsCoherent] (g : A ⟶ B) [Epi g] :
    specialFiberSupport R B ≤ specialFiberSupport R A := fun _ hz ↦
  supportSet_subset_of_epi g hz

private lemma valSnapperSheaf_tensor_dual_eq_of_avoiding (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ}
    (ih : ∀ (𝒬' : 𝒳.Modules) [𝒬'.IsCoherent]
      (ht' : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬')
      (ℒs' : Fin n → InvertibleSheaf 𝒳),
      topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬' :
        Set (specialFiber (NormedField.valuationSubring K) 𝒳)) < (n : WithBot ℕ∞) →
      valSnapperSheaf K 𝒳 n 𝒬' ht' ℒs' = 0)
    (Z : Closeds (specialFiber (NormedField.valuationSubring K) 𝒳))
    (hZ : topologicalKrullDim (Z : Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤
      (n : WithBot ℕ∞))
    (M : InvertibleSheaf 𝒳) (s : Γ(M.obj, ⊤))
    (hmiss : ∀ C ∈ irreducibleComponents
        (Z : Set (specialFiber (NormedField.valuationSubring K) 𝒳)),
      ∃ z ∈ C, specialFiberFst (NormedField.valuationSubring K) 𝒳 z.1 ∈
        M.obj.nonvanishingLocus s)
    (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (h𝒢_le : specialFiberSupport (NormedField.valuationSubring K) 𝒢 ≤ Z)
    (ℒs' : Fin n → InvertibleSheaf 𝒳) :
    let _ : ((InvertibleSheaf.dual M).obj ⊗ 𝒢).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := NormedField.valuationSubring K)
        (InvertibleSheaf.dual M) 𝒢
    valSnapperSheaf K 𝒳 n ((InvertibleSheaf.dual M).obj ⊗ 𝒢)
        (isBaseTorsion_tensor_invertible (InvertibleSheaf.dual M) ht) ℒs' =
      valSnapperSheaf K 𝒳 n 𝒢 ht ℒs' := by
  dsimp only
  let R := NormedField.valuationSubring K
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : (InvertibleSheaf.dual M).obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (InvertibleSheaf.dual M).obj)
  let _ : ((InvertibleSheaf.dual M).obj ⊗ 𝒢).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := NormedField.valuationSubring K)
      (InvertibleSheaf.dual M) 𝒢
  let φ := multSectionMor M s 𝒢
  have _ : (kernel φ).IsCoherent := inferInstance
  have _ : (cokernel φ).IsCoherent := inferInstance
  have _ : (Abelian.image φ).IsCoherent := isCoherent_image_v φ
  have htM := isBaseTorsion_tensor_invertible (InvertibleSheaf.dual M) ht
  have htK : IsBaseTorsion R 𝒳 (kernel φ) := isBaseTorsion_sub_mono (kernel.ι φ) htM
  have htC : IsBaseTorsion R 𝒳 (cokernel φ) := isBaseTorsion_quot_epi (cokernel.π φ) ht
  have htI : IsBaseTorsion R 𝒳 (Abelian.image φ) :=
    isBaseTorsion_sub_mono (Abelian.image.ι φ) ht
  have hS₁ := shortExact_kernel_factorThruImage_v φ
  have hS₂ := shortExact_image_cokernel_v φ
  have hsub := supportSet_kernel_cokernel_multSectionMor_subset M s 𝒢
  have hK_le : specialFiberSupport R (kernel φ) ≤ Z := fun z hz ↦
    h𝒢_le (hsub.1 hz).1
  have hC_le : specialFiberSupport R (cokernel φ) ≤ Z := fun z hz ↦
    h𝒢_le (hsub.2 hz).1
  have hK_dim :
      topologicalKrullDim (specialFiberSupport R (kernel φ) : Set (specialFiber R 𝒳)) <
        (n : WithBot ℕ∞) := by
    refine topologicalKrullDim_lt_of_closed_miss_irreducibleComponents hK_le hZ fun C hC ↦ ?_
    obtain ⟨z, hzC, hznv⟩ := hmiss C hC
    exact ⟨z, hzC, fun hzK ↦ (hsub.1 hzK).2 hznv⟩
  have hC_dim :
      topologicalKrullDim (specialFiberSupport R (cokernel φ) : Set (specialFiber R 𝒳)) <
        (n : WithBot ℕ∞) := by
    refine topologicalKrullDim_lt_of_closed_miss_irreducibleComponents hC_le hZ fun C hC ↦ ?_
    obtain ⟨z, hzC, hznv⟩ := hmiss C hC
    exact ⟨z, hzC, fun hzC' ↦ (hsub.2 hzC').2 hznv⟩
  have hK0 : valSnapperSheaf K 𝒳 n (kernel φ) htK ℒs' = 0 :=
    ih (kernel φ) htK ℒs' hK_dim
  have hC0 : valSnapperSheaf K 𝒳 n (cokernel φ) htC ℒs' = 0 :=
    ih (cokernel φ) htC ℒs' hC_dim
  have hadd₁ := valSnapperSheaf_add_of_shortExact K 𝒳 n hS₁ htK htI ℒs'
  have hadd₂ := valSnapperSheaf_add_of_shortExact K 𝒳 n hS₂ htI htC ℒs'
  change valSnapperSheaf K 𝒳 n ((InvertibleSheaf.dual M).obj ⊗ 𝒢) htM ℒs' =
    valSnapperSheaf K 𝒳 n (kernel φ) htK ℒs' +
      valSnapperSheaf K 𝒳 n (Abelian.image φ) htI ℒs' at hadd₁
  change valSnapperSheaf K 𝒳 n 𝒢 ht ℒs' =
    valSnapperSheaf K 𝒳 n (Abelian.image φ) htI ℒs' +
      valSnapperSheaf K 𝒳 n (cokernel φ) htC ℒs' at hadd₂
  linarith

/-- Krull-dimension vanishing for `valSnapperSheaf`: if the special-fiber support of an
`R`-torsion coherent sheaf `𝒬` has `topologicalKrullDim < n`, then `valSnapperSheaf K 𝒳 n`
vanishes on `𝒬` for every `n`-tuple of invertible sheaves. -/
theorem valSnapperSheaf_eq_zero_of_dim_lt (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] :
    ∀ (n : ℕ) (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
      (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
      (ℒs : Fin n → InvertibleSheaf 𝒳),
      topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
        Set (specialFiber (NormedField.valuationSubring K) 𝒳)) < (n : WithBot ℕ∞) →
      valSnapperSheaf K 𝒳 n 𝒬 ht ℒs = 0 := by
  intro n
  induction n with
  | zero =>
    intro 𝒬 _ ht ℒs hdim
    let R := NormedField.valuationSubring K
    have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    have hbot : specialFiberSupport R 𝒬 = ⊥ := by
      apply eq_bot_iff.mpr
      intro z hz
      exfalso
      have hnonneg :
          (0 : WithBot ℕ∞) ≤
            topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) :=
        Order.krullDim_nonneg_iff.mpr
          ⟨⟨closure {⟨z, hz⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact not_lt_of_ge hnonneg hdim
    have hz : IsZero 𝒬 := (isZero_iff_specialFiberSupport_eq_bot K 𝒬 ht).mpr hbot
    exact valSnapperSheaf_isZero K 𝒳 0 hz ht ℒs
  | succ n ih =>
    intro 𝒬 _ ht ℒs hdim
    let R := NormedField.valuationSubring K
    have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    have hZ : topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) ≤
        (n : WithBot ℕ∞) :=
      withBot_lt_succ_iff_le.mp hdim
    let Z := specialFiberSupport R 𝒬
    obtain ⟨S_pt, hS_pt⟩ := exists_finset_avoiding_irreducibleComponents K 𝒳 Z
    obtain ⟨A, B, sA, sB, hmk, hsA, hsB⟩ := exists_avoiding_finset_pair R (ℒs 0) S_pt
    have hmissA : ∀ C ∈ irreducibleComponents (Z : Set (specialFiber R 𝒳)),
        ∃ z ∈ C, specialFiberFst R 𝒳 z.1 ∈ A.obj.nonvanishingLocus sA := fun C hC ↦ by
      obtain ⟨z, hzC, hzm⟩ := hS_pt C hC
      exact ⟨z, hzC, hsA _ hzm⟩
    have hmissB : ∀ C ∈ irreducibleComponents (Z : Set (specialFiber R 𝒳)),
        ∃ z ∈ C, specialFiberFst R 𝒳 z.1 ∈ B.obj.nonvanishingLocus sB := fun C hC ↦ by
      obtain ⟨z, hzC, hzm⟩ := hS_pt C hC
      exact ⟨z, hzC, hsB _ hzm⟩
    let L0 := ℒs 0
    have _ : (L0.dual.obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) L0.dual 𝒬
    have ht0 := isBaseTorsion_tensor_invertible L0.dual ht
    have hsupp0 : specialFiberSupport R (L0.dual.obj ⊗ 𝒬) ≤ Z := fun z hz ↦ by
      change specialFiberFst R 𝒳 z ∈ supportSet (L0.dual.obj ⊗ 𝒬) at hz
      rw [supportSet_tensor_invertible] at hz
      exact hz
    have h1 := valSnapperSheaf_tensor_dual_eq_of_avoiding K 𝒳 ih Z hZ A sA hmissA
      (L0.dual.obj ⊗ 𝒬) ht0 hsupp0 (ℒs ∘ Fin.succ)
    have h2 := valSnapperSheaf_tensor_dual_eq_of_avoiding K 𝒳 ih Z hZ B sB hmissB
      𝒬 ht le_rfl (ℒs ∘ Fin.succ)
    have hmk_iso :
        LineBundleClass.mk (A.dual.tensorProduct L0.dual) = LineBundleClass.mk B.dual := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
        ← LineBundleClass.inv_mk, hmk, mul_inv, mul_comm]
    obtain ⟨eAB⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_iso
    have _ : (A.dual.obj ⊗ (L0.dual.obj ⊗ 𝒬)).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) A.dual (L0.dual.obj ⊗ 𝒬)
    have _ : (B.dual.obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) B.dual 𝒬
    have eIso : A.dual.obj ⊗ (L0.dual.obj ⊗ 𝒬) ≅ B.dual.obj ⊗ 𝒬 :=
      (α_ A.dual.obj L0.dual.obj 𝒬).symm ≪≫
        whiskerRightIso ((InvertibleSheaf.tensorProductObjIso A.dual L0.dual).symm ≪≫ eAB) 𝒬
    have hiso := valSnapperSheaf_congr_iso K 𝒳 n eIso
      (isBaseTorsion_tensor_invertible A.dual ht0)
      (isBaseTorsion_tensor_invertible B.dual ht) (ℒs ∘ Fin.succ)
    have hsucc := valSnapperSheaf_succ K 𝒳 n 𝒬 ht ℒs
    have h0eq :
        valSnapperSheaf K 𝒳 n (L0.dual.obj ⊗ 𝒬) ht0 (ℒs ∘ Fin.succ) =
          valSnapperSheaf K 𝒳 n 𝒬 ht (ℒs ∘ Fin.succ) :=
      h1.symm.trans (hiso.trans h2)
    rw [hsucc, h0eq, sub_self]

private lemma nonempty_dual_dual_iso_v {Y : Scheme.{u}} (L : InvertibleSheaf Y) :
    Nonempty ((InvertibleSheaf.dual (InvertibleSheaf.dual L)).obj ≅ L.obj) :=
  LineBundleClass.mk_eq_mk_iff.mp (by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv])

private lemma nonempty_dual_trivial_iso_v (Y : Scheme.{u}) :
    Nonempty ((InvertibleSheaf.dual (InvertibleSheaf.trivial Y)).obj ≅ 𝟙_ Y.Modules) := by
  have hmk : LineBundleClass.mk (InvertibleSheaf.dual (InvertibleSheaf.trivial Y)) =
      LineBundleClass.mk (InvertibleSheaf.trivial Y) := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_trivial, inv_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨e ≪≫ InvertibleSheaf.trivialObjIsoUnit Y⟩

private lemma nonempty_dual_tensorProduct_iso_v {Y : Scheme.{u}} (A B : InvertibleSheaf Y) :
    Nonempty ((InvertibleSheaf.dual (A.tensorProduct B)).obj ≅ B.dual.obj ⊗ A.dual.obj) := by
  have hmk : LineBundleClass.mk (InvertibleSheaf.dual (A.tensorProduct B)) =
      LineBundleClass.mk (B.dual.tensorProduct A.dual) := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      ← LineBundleClass.inv_mk, mul_inv, mul_comm]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨e ≪≫ InvertibleSheaf.tensorProductObjIso B.dual A.dual⟩

/-- Tensoring a coherent torsion sheaf `𝒬` by an invertible sheaf `L` leaves
`valSnapperSheaf K 𝒳 n 𝒬 ht ℒs` invariant once
`topologicalKrullDim (specialFiberSupport R 𝒬) ≤ n`. -/
theorem valSnapperSheaf_tensor_invertible_eq (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (L : InvertibleSheaf 𝒳) (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤ (n : WithBot ℕ∞))
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    let _ : (L.obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := NormedField.valuationSubring K) L 𝒬
    valSnapperSheaf K 𝒳 n (L.obj ⊗ 𝒬) (isBaseTorsion_tensor_invertible L ht) ℒs =
      valSnapperSheaf K 𝒳 n 𝒬 ht ℒs := by
  dsimp only
  let R := NormedField.valuationSubring K
  have _ : (L.obj ⊗ 𝒬).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L 𝒬
  have _ : ((L.dual).dual.obj ⊗ 𝒬).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) L.dual.dual 𝒬
  have hlt : topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) <
      ((n + 1 : ℕ) : WithBot ℕ∞) :=
    lt_of_le_of_lt hdim (by exact_mod_cast Nat.lt_succ_self n)
  have hzero := valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 (n + 1) 𝒬 ht (Fin.cons L.dual ℒs) hlt
  rw [valSnapperSheaf_succ K 𝒳 n 𝒬 ht (Fin.cons L.dual ℒs)] at hzero
  have h0 : (Fin.cons L.dual ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) 0 = L.dual := rfl
  have hsucc :
      (Fin.cons L.dual ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) ∘ Fin.succ = ℒs := by
    funext i; simp
  obtain ⟨e⟩ := nonempty_dual_dual_iso_v L
  have hcongr := valSnapperSheaf_congr_iso K 𝒳 n (whiskerRightIso e 𝒬)
    (isBaseTorsion_tensor_invertible L.dual.dual ht)
    (isBaseTorsion_tensor_invertible L ht) ℒs
  change _ = valSnapperSheaf K 𝒳 n (L.obj ⊗ 𝒬) _ ℒs at hcongr
  rw [h0, hsucc, hcongr] at hzero
  linarith

/-- Additivity of `valSnapperSheaf` in the head slot under `tensorProduct`. -/
theorem valSnapperSheaf_cons_tensorProduct (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
        Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤
      ((n + 1 : ℕ) : WithBot ℕ∞))
    (A B : InvertibleSheaf 𝒳) (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (n + 1) 𝒬 ht (Fin.cons (A.tensorProduct B) ℒs) =
      valSnapperSheaf K 𝒳 (n + 1) 𝒬 ht (Fin.cons A ℒs) +
        valSnapperSheaf K 𝒳 (n + 1) 𝒬 ht (Fin.cons B ℒs) := by
  let R := NormedField.valuationSubring K
  have _ : (A.dual.obj ⊗ 𝒬).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) A.dual 𝒬
  have hs1 := valSnapperSheaf_succ K 𝒳 n 𝒬 ht (Fin.cons (A.tensorProduct B) ℒs)
  have hsA := valSnapperSheaf_succ K 𝒳 n 𝒬 ht (Fin.cons A ℒs)
  have hsB := valSnapperSheaf_succ K 𝒳 n 𝒬 ht (Fin.cons B ℒs)
  have hsAB := valSnapperSheaf_succ K 𝒳 n (A.dual.obj ⊗ 𝒬)
    (isBaseTorsion_tensor_invertible A.dual ht) (Fin.cons B ℒs)
  dsimp only at hs1 hsA hsB hsAB
  have htl := valSnapperSheaf_tensor_invertible_eq K 𝒳 A.dual 𝒬 ht hdim (Fin.cons B ℒs)
  have hc (M : InvertibleSheaf 𝒳) :
      (Fin.cons M ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) 0 = M ∧
      (Fin.cons M ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) ∘ Fin.succ = ℒs :=
    ⟨rfl, funext fun i ↦ by simp⟩
  obtain ⟨eAB⟩ := nonempty_dual_tensorProduct_iso_v A B
  have eF : (A.tensorProduct B).dual.obj ⊗ 𝒬 ≅ B.dual.obj ⊗ (A.dual.obj ⊗ 𝒬) :=
    whiskerRightIso eAB 𝒬 ≪≫ α_ B.dual.obj A.dual.obj 𝒬
  have _ : ((A.tensorProduct B).dual.obj ⊗ 𝒬).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) (A.tensorProduct B).dual 𝒬
  have _ : (B.dual.obj ⊗ (A.dual.obj ⊗ 𝒬)).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) B.dual (A.dual.obj ⊗ 𝒬)
  have heq_F := valSnapperSheaf_congr_iso K 𝒳 n eF
    (isBaseTorsion_tensor_invertible (A.tensorProduct B).dual ht)
    (isBaseTorsion_tensor_invertible B.dual (isBaseTorsion_tensor_invertible A.dual ht)) ℒs
  rw [(hc (A.tensorProduct B)).1, (hc (A.tensorProduct B)).2] at hs1
  rw [(hc A).1, (hc A).2] at hsA
  rw [(hc B).1, (hc B).2] at hsB hsAB
  linarith

/-- Placing `InvertibleSheaf.trivial 𝒳` in the head slot makes `valSnapperSheaf` vanish. -/
theorem valSnapperSheaf_cons_trivial (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (n + 1) 𝒬 ht (Fin.cons (InvertibleSheaf.trivial 𝒳) ℒs) = 0 := by
  let R := NormedField.valuationSubring K
  have _ : ((InvertibleSheaf.trivial 𝒳).dual.obj ⊗ 𝒬).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) (InvertibleSheaf.trivial 𝒳).dual 𝒬
  have hs := valSnapperSheaf_succ K 𝒳 n 𝒬 ht (Fin.cons (InvertibleSheaf.trivial 𝒳) ℒs)
  dsimp only at hs
  have h0 :
      (Fin.cons (InvertibleSheaf.trivial 𝒳) ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) 0 =
        InvertibleSheaf.trivial 𝒳 := rfl
  have hsucc :
      (Fin.cons (InvertibleSheaf.trivial 𝒳) ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) ∘
          Fin.succ =
        ℒs := funext fun i ↦ by simp
  obtain ⟨e⟩ := nonempty_dual_trivial_iso_v 𝒳
  have eF : (InvertibleSheaf.trivial 𝒳).dual.obj ⊗ 𝒬 ≅ 𝒬 :=
    whiskerRightIso e 𝒬 ≪≫ λ_ 𝒬
  have heq := valSnapperSheaf_congr_iso K 𝒳 n eF
    (isBaseTorsion_tensor_invertible (InvertibleSheaf.trivial 𝒳).dual ht) ht ℒs
  rw [h0, hsucc] at hs
  linarith

private lemma update_comp_swap_eq_cons_v {α : Type*} {n : ℕ} (Ls : Fin (n + 1) → α)
    (i : Fin (n + 1)) (M : α) :
    Function.update Ls i M ∘ ⇑(Equiv.swap (0 : Fin (n + 1)) i) =
      Fin.cons M ((Ls ∘ ⇑(Equiv.swap (0 : Fin (n + 1)) i)) ∘ Fin.succ) := by
  funext j
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · simp
  · have hne : (Equiv.swap (0 : Fin (n + 1)) i) r.succ ≠ i := by
      intro heq
      have hinj := (Equiv.swap (0 : Fin (n + 1)) i).injective
        (heq.trans (Equiv.swap_apply_left (0 : Fin (n + 1)) i).symm)
      exact Fin.succ_ne_zero r hinj
    simp [hne]

/-- Additivity of `valSnapperSheaf` under `Function.update` with `tensorProduct`. -/
theorem valSnapperSheaf_update_tensorProduct (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤ (n : WithBot ℕ∞))
    (ℒs : Fin n → InvertibleSheaf 𝒳) (i : Fin n) (A B : InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i (A.tensorProduct B)) =
      valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i A) +
        valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i B) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let σ := Equiv.swap (0 : Fin (m + 1)) i
    rw [← valSnapperSheaf_perm K 𝒳 𝒬 ht σ (Function.update ℒs i (A.tensorProduct B)),
      ← valSnapperSheaf_perm K 𝒳 𝒬 ht σ (Function.update ℒs i A),
      ← valSnapperSheaf_perm K 𝒳 𝒬 ht σ (Function.update ℒs i B),
      update_comp_swap_eq_cons_v, update_comp_swap_eq_cons_v, update_comp_swap_eq_cons_v]
    exact valSnapperSheaf_cons_tensorProduct K 𝒳 𝒬 ht hdim A B ((ℒs ∘ ⇑σ) ∘ Fin.succ)

/-- Vanishing of `valSnapperSheaf` when any slot is `InvertibleSheaf.trivial 𝒳`. -/
theorem valSnapperSheaf_update_trivial (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (ℒs : Fin n → InvertibleSheaf 𝒳) (i : Fin n) :
    valSnapperSheaf K 𝒳 n 𝒬 ht
        (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let σ := Equiv.swap (0 : Fin (m + 1)) i
    rw [← valSnapperSheaf_perm K 𝒳 𝒬 ht σ
        (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)),
      update_comp_swap_eq_cons_v]
    exact valSnapperSheaf_cons_trivial K 𝒳 m 𝒬 ht ((ℒs ∘ ⇑σ) ∘ Fin.succ)

/-- Negation of `valSnapperSheaf` under dualizing slot `i`. -/
theorem valSnapperSheaf_update_dual (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤ (n : WithBot ℕ∞))
    (ℒs : Fin n → InvertibleSheaf 𝒳) (i : Fin n) (A : InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i A.dual) =
      -valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i A) := by
  have hmk : LineBundleClass.mk (A.tensorProduct A.dual) =
      LineBundleClass.mk (InvertibleSheaf.trivial 𝒳) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel,
      LineBundleClass.mk_trivial]
  have hcongr :
      valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) =
        valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i (A.tensorProduct A.dual)) := by
    refine valSnapperSheaf_congr_mk K 𝒳 n 𝒬 ht fun j ↦ ?_
    by_cases hij : j = i
    · subst hij; simp [hmk]
    · simp [Function.update_of_ne hij]
  have htriv := valSnapperSheaf_update_trivial K 𝒳 n 𝒬 ht ℒs i
  have hadd := valSnapperSheaf_update_tensorProduct K 𝒳 𝒬 ht hdim ℒs i A A.dual
  rw [hcongr, hadd] at htriv
  linarith

/-- Taking the `a`-th tensor power in slot `i` scales `valSnapperSheaf` by `(a : ℝ)`. -/
theorem valSnapperSheaf_update_npow (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤ (n : WithBot ℕ∞))
    (ℒs : Fin n → InvertibleSheaf 𝒳) (i : Fin n) (A : InvertibleSheaf 𝒳) (a : ℕ) :
    valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i (A.npow a)) =
      (a : ℝ) * valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i A) := by
  induction a with
  | zero =>
    have htriv :
        valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i (A.npow 0)) =
          valSnapperSheaf K 𝒳 n 𝒬 ht
            (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) := by
      refine valSnapperSheaf_congr_mk K 𝒳 n 𝒬 ht fun j ↦ ?_
      by_cases hij : j = i
      · subst hij; simp [LineBundleClass.mk_trivial]
      · simp [Function.update_of_ne hij]
    rw [htriv, valSnapperSheaf_update_trivial, Nat.cast_zero, zero_mul]
  | succ m ih =>
    have hcongr :
        valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update ℒs i (A.npow (m + 1))) =
          valSnapperSheaf K 𝒳 n 𝒬 ht
            (Function.update ℒs i (A.tensorProduct (A.npow m))) := by
      refine valSnapperSheaf_congr_mk K 𝒳 n 𝒬 ht fun j ↦ ?_
      by_cases hij : j = i
      · subst hij
        simp [LineBundleClass.mk_tensorProduct, mul_comm]
      · simp [Function.update_of_ne hij]
    rw [hcongr, valSnapperSheaf_update_tensorProduct K 𝒳 𝒬 ht hdim ℒs i A (A.npow m), ih]
    push_cast
    ring

/-- Congruence of `valSnapperSheaf` under morphisms whose kernel and cokernel have special-fiber
support of Krull dimension `< n`. -/
theorem valSnapperSheaf_congr_of_support_dim_lt (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) {𝒢₁ 𝒢₂ : 𝒳.Modules} [𝒢₁.IsCoherent] [𝒢₂.IsCoherent]
    (f : 𝒢₁ ⟶ 𝒢₂)
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢₁)
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢₂)
    (hker : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) (kernel f) :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) < (n : WithBot ℕ∞))
    (hcok : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) (cokernel f) :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) < (n : WithBot ℕ∞))
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒢₁ ht₁ ℒs = valSnapperSheaf K 𝒳 n 𝒢₂ ht₂ ℒs := by
  let R := NormedField.valuationSubring K
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : (kernel f).IsCoherent := inferInstance
  have _ : (cokernel f).IsCoherent := inferInstance
  have _ : (Abelian.image f).IsCoherent := isCoherent_image_v f
  have htK := isBaseTorsion_sub_mono (kernel.ι f) ht₁
  have htC := isBaseTorsion_quot_epi (cokernel.π f) ht₂
  have htI := isBaseTorsion_sub_mono (Abelian.image.ι f) ht₂
  have hS₁ := shortExact_kernel_factorThruImage_v f
  have hS₂ := shortExact_image_cokernel_v f
  have hK0 := valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 n (kernel f) htK ℒs hker
  have hC0 := valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 n (cokernel f) htC ℒs hcok
  have hadd₁ := valSnapperSheaf_add_of_shortExact K 𝒳 n hS₁ htK htI ℒs
  have hadd₂ := valSnapperSheaf_add_of_shortExact K 𝒳 n hS₂ htI htC ℒs
  change valSnapperSheaf K 𝒳 n 𝒢₁ ht₁ ℒs =
    valSnapperSheaf K 𝒳 n (kernel f) htK ℒs +
      valSnapperSheaf K 𝒳 n (Abelian.image f) htI ℒs at hadd₁
  change valSnapperSheaf K 𝒳 n 𝒢₂ ht₂ ℒs =
    valSnapperSheaf K 𝒳 n (Abelian.image f) htI ℒs +
      valSnapperSheaf K 𝒳 n (cokernel f) htC ℒs at hadd₂
  linarith

end VanishingAndMultilinearity

end AlgebraicGeometry.ValVanishing
