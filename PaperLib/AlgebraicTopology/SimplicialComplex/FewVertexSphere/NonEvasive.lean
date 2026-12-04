module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MayerVietoris
public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedBetti
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Non-Evasive Simplicial Precomplexes and Welker's Subdivision Theorem

Combinatorial and homological theory of non-evasive simplicial precomplexes: elementary vertex
evaporation via links and deletions, invariance under injective vertex relabelings and simplicial
equivalences, non-evasiveness of finite simplicial cones and simplices, vanishing of reduced
simplicial homology and reduced Betti numbers via Mayer–Vietoris gluing, collapsibility of finite
cones, and Welker's theorem that the first barycentric subdivision of every collapsible simplicial
precomplex is non-evasive.

## Main declarations

- `PreAbstractSimplicialComplex.NonEvasive`, `PreAbstractSimplicialComplex.nonEvasive_point`,
  `PreAbstractSimplicialComplex.NonEvasive.ne_bot`,
  `PreAbstractSimplicialComplex.not_nonEvasive_bot`,
  `PreAbstractSimplicialComplex.NonEvasive.finite_faces`,
  `PreAbstractSimplicialComplex.NonEvasive.map`,
  `PreAbstractSimplicialComplex.NonEvasive.of_map`,
  `PreAbstractSimplicialComplex.nonEvasive_map_iff`,
  `PreAbstractSimplicialComplex.SimplicialEquiv.nonEvasive_iff`.
- `PreAbstractSimplicialComplex.isCone_iff_of_notMem`,
  `PreAbstractSimplicialComplex.NonEvasive.of_isCone`,
  `PreAbstractSimplicialComplex.nonEvasive_simplex`,
  `PreAbstractSimplicialComplex.closedStar_singleton_inf_deletion`,
  `PreAbstractSimplicialComplex.NonEvasive.subsingleton_reducedSimplicialHomology`,
  `PreAbstractSimplicialComplex.NonEvasive.orderFreeReducedBetti_eq_zero`,
  `PreAbstractSimplicialComplex.orderFreeReducedBetti_map_of_injective`,
  `PreAbstractSimplicialComplex.reducedBettiNumber_eq_orderFreeReducedBetti_of_ne_bot`,
  `PreAbstractSimplicialComplex.NonEvasive.reducedBettiNumber_eq_zero`,
  `PreAbstractSimplicialComplex.NonEvasive.totalReducedBetti_eq_zero`.
- `PreAbstractSimplicialComplex.Collapsible.of_isCone`,
  `PreAbstractSimplicialComplex.finite_faces_barycentricSubdivision_of_finite`,
  `PreAbstractSimplicialComplex.barycentricSubdivision_eq_bot_iff`,
  `PreAbstractSimplicialComplex.Collapsible.nonEvasive_barycentricSubdivision`,
  `PreAbstractSimplicialComplex.nonEvasive_fin3_witness`.
-/

@[expose] public section

open CategoryTheory Finset Limits

universe u v

namespace PreAbstractSimplicialComplex

/-! ### 1. Non-evasive simplicial precomplexes, cones, and reduced acyclicity -/

section NonEvasiveBasic

/-- Inductive characterization of **non-evasive** simplicial precomplexes: a single-vertex
precomplex `point v` is non-evasive, and a precomplex `K` with an active vertex `v` whose vertex
link `link K {v}` and vertex deletion `deletion K {v}` are both non-evasive is non-evasive. -/
inductive NonEvasive {ι : Type*} [DecidableEq ι] : PreAbstractSimplicialComplex ι → Prop
  /-- Every single-vertex precomplex `point v` is non-evasive. -/
  | point (v : ι) : NonEvasive (point v)
  /-- Elementary vertex evaporation: if `{v} ∈ K` and both `link K {v}` and `deletion K {v}` are
  non-evasive, then `K` is non-evasive. -/
  | step {K : PreAbstractSimplicialComplex ι} (v : ι)
      (hv : ({v} : Finset ι) ∈ K)
      (hlink : NonEvasive (link K {v}))
      (hdel : NonEvasive (deletion K {v})) : NonEvasive K

/-- Every single-vertex precomplex is non-evasive. -/
@[simp]
theorem nonEvasive_point {ι : Type*} [DecidableEq ι] (v : ι) : (point v).NonEvasive :=
  NonEvasive.point v

/-- Every non-evasive simplicial precomplex is nonempty (`≠ ⊥`). -/
theorem NonEvasive.ne_bot {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (h : K.NonEvasive) : K ≠ ⊥ := by
  cases h with
  | point v => exact point_ne_bot v
  | step v hv _ _ =>
    intro hbot
    rw [hbot] at hv
    exact hv

/-- The void precomplex `⊥` is not non-evasive. -/
@[simp]
theorem not_nonEvasive_bot {ι : Type*} [DecidableEq ι] :
    ¬ (⊥ : PreAbstractSimplicialComplex ι).NonEvasive :=
  fun h ↦ h.ne_bot rfl

/-- Every non-evasive simplicial precomplex has finitely many faces. -/
theorem NonEvasive.finite_faces {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (h : K.NonEvasive) : K.faces.Finite := by
  induction h with
  | point v =>
    exact (Set.finite_singleton {v}).subset fun _ hσ ↦ mem_point.mp hσ
  | @step M v _ _ _ ih_link ih_del =>
    have hstar : (closedStar M {v}).faces.Finite := finite_faces_closedStar_iff.mpr ih_link
    rw [← closedStar_sup_deletion (K := M) (σ := {v})]
    exact hstar.union ih_del

private lemma map_injective_of_injective {ι κ : Type*} [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (fun K : PreAbstractSimplicialComplex ι ↦ K.map f) := by
  intro K L hKL
  apply SetLike.ext'
  apply (Finset.image_injective hf).image_injective
  exact congrArg PreAbstractSimplicialComplex.faces hKL

/-- Injective vertex relabeling preserves non-evasiveness. -/
theorem NonEvasive.map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ}
    (h : K.NonEvasive) (hf : Function.Injective f) : (K.map f).NonEvasive := by
  induction h with
  | point v =>
    rw [map_point]
    exact .point (f v)
  | @step M v hv _ _ ih_link ih_del =>
    have hfv : ({f v} : Finset κ) ∈ M.map f :=
      mem_map_iff.mpr ⟨{v}, hv, Finset.image_singleton f v⟩
    have hlk : link (M.map f) {f v} = (link M {v}).map f := by
      rw [← Finset.image_singleton f v, map_link f hf]
    have hdl : deletion (M.map f) {f v} = (deletion M {v}).map f := by
      rw [← Finset.image_singleton f v, map_deletion f hf]
    refine .step (f v) hfv ?_ ?_
    · rw [hlk]
      exact ih_link
    · rw [hdl]
      exact ih_del

private lemma nonEvasive_of_map_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) {N : PreAbstractSimplicialComplex κ}
    (hN : N.NonEvasive) :
    ∀ K : PreAbstractSimplicialComplex ι, K.map f = N → K.NonEvasive := by
  induction hN with
  | point w =>
    intro K hK
    have hw : ({w} : Finset κ) ∈ K.map f := by
      rw [hK]
      exact mem_point.mpr rfl
    obtain ⟨σ, hσK, hσw⟩ := mem_map_iff.mp hw
    obtain ⟨v, hvσ⟩ := (K.isRelLowerSet_faces hσK).1
    have hfv : f v = w := by
      have hmem : f v ∈ σ.image f := Finset.mem_image_of_mem f hvσ
      rw [hσw] at hmem
      exact Finset.mem_singleton.mp hmem
    have hKp : K = point v := by
      apply map_injective_of_injective hf
      dsimp only
      rw [hK, map_point, hfv]
    rw [hKp]
    exact .point v
  | @step M w hw _ _ ih_link ih_del =>
    intro K hK
    have hw' : ({w} : Finset κ) ∈ K.map f := hK ▸ hw
    obtain ⟨σ, hσK, hσw⟩ := mem_map_iff.mp hw'
    obtain ⟨v, hvσ⟩ := (K.isRelLowerSet_faces hσK).1
    have hfv : f v = w := by
      have hmem : f v ∈ σ.image f := Finset.mem_image_of_mem f hvσ
      rw [hσw] at hmem
      exact Finset.mem_singleton.mp hmem
    have hvK : ({v} : Finset ι) ∈ K := singleton_mem_of_mem hσK hvσ
    have hlk : (link K {v}).map f = link M {w} := by
      rw [map_link f hf, Finset.image_singleton, hfv, hK]
    have hdl : (deletion K {v}).map f = deletion M {w} := by
      rw [map_deletion f hf, Finset.image_singleton, hfv, hK]
    exact .step v hvK (ih_link (link K {v}) hlk) (ih_del (deletion K {v}) hdl)

/-- Injective vertex relabeling reflects non-evasiveness. -/
theorem NonEvasive.of_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ}
    (hf : Function.Injective f) (h : (K.map f).NonEvasive) : K.NonEvasive :=
  nonEvasive_of_map_eq hf h K rfl

/-- Injective vertex relabeling preserves and reflects non-evasiveness. -/
@[simp]
theorem nonEvasive_map_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).NonEvasive ↔ K.NonEvasive :=
  ⟨NonEvasive.of_map hf, fun h ↦ h.map hf⟩

/-- Simplicially equivalent precomplexes are simultaneously non-evasive. -/
theorem SimplicialEquiv.nonEvasive_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : SimplicialEquiv K L) : K.NonEvasive ↔ L.NonEvasive := by
  have hmap : K.map e = L := by
    refine SetLike.ext fun τ ↦ ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (e.image_mem_iff σ).mpr hσ
    · intro hτ
      have hpre : τ.image e.symm ∈ K := by
        rw [← e.image_mem_iff]
        have himg : (τ.image e.symm).image e = τ := by
          ext y
          simp
        rw [himg]
        exact hτ
      refine ⟨τ.image e.symm, hpre, ?_⟩
      ext y
      simp
  have hinj : Function.Injective (e : ι → κ) := e.toEquiv.injective
  rw [← hmap]
  exact (nonEvasive_map_iff hinj).symm

/-- Characterization of `K.IsCone v` requiring `insert v σ ∈ K` only for faces missing `v`. -/
theorem isCone_iff_of_notMem {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} :
    K.IsCone v ↔ ({v} : Finset ι) ∈ K ∧ ∀ σ ∈ K, v ∉ σ → insert v σ ∈ K := by
  refine ⟨fun h ↦ ⟨h.apex_mem, fun _ hσ _ ↦ h.insert_mem hσ⟩, fun ⟨hapex, hins⟩ ↦ ⟨hapex, ?_⟩⟩
  intro σ hσ
  by_cases hv : v ∈ σ
  · rwa [Finset.insert_eq_of_mem hv]
  · exact hins σ hσ hv

private lemma isCone_link_of_isCone {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v u : ι}
    (hcone : K.IsCone v) (hu : ({u} : Finset ι) ∈ K) (hvu : v ≠ u) :
    (link K {u}).IsCone v where
  apex_mem := by
    refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty v, ?_, ?_⟩
    · exact Finset.disjoint_singleton.mpr hvu
    · rw [Finset.singleton_union]
      exact hcone.insert_mem hu
  insert_mem ρ hρ := by
    obtain ⟨_, hdis, hρu⟩ := mem_link_nonempty.mp hρ
    refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty v ρ, ?_, ?_⟩
    · exact Finset.disjoint_insert_left.mpr ⟨Finset.mem_singleton.not.mpr hvu, hdis⟩
    · rw [Finset.insert_union]
      exact hcone.insert_mem hρu

private lemma nonEvasive_of_isCone_aux {ι : Type*} [DecidableEq ι] (v : ι) :
    ∀ n : ℕ, ∀ K : PreAbstractSimplicialComplex ι,
      K.faces.Finite → K.faces.ncard = n → K.IsCone v → K.NonEvasive := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hfin hncard hcone
    rcases eq_or_ne K (point v) with rfl | hne
    · exact .point v
    · obtain ⟨σ, hσ, hvσ⟩ := hcone.exists_notMem_of_ne_point hne
      obtain ⟨u, huσ⟩ := (K.isRelLowerSet_faces hσ).1
      have hvu : v ≠ u := fun h ↦ hvσ (h ▸ huσ)
      have hu : ({u} : Finset ι) ∈ K := singleton_mem_of_mem hσ huσ
      have hfin_lk : (link K {u}).faces.Finite := hfin.subset link_le
      have hfin_dl : (deletion K {u}).faces.Finite := hfin.subset deletion_le
      have hlt_lk : (link K {u}).faces.ncard < n := by
        rw [← hncard]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨link_le, fun heq ↦ ?_⟩) hfin
        have hu_lk : ({u} : Finset ι) ∈ (link K {u}).faces :=
          heq.symm ▸ (hu : ({u} : Finset ι) ∈ K.faces)
        exact Finset.disjoint_singleton.mp (mem_link_nonempty.mp hu_lk).2.1 rfl
      have hlt_dl : (deletion K {u}).faces.ncard < n := by
        rw [← hncard]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨deletion_le, fun heq ↦ ?_⟩) hfin
        have hu_dl : ({u} : Finset ι) ∈ (deletion K {u}).faces :=
          heq.symm ▸ (hu : ({u} : Finset ι) ∈ K.faces)
        exact (mem_deletion.mp hu_dl).2 Finset.Subset.rfl
      refine .step u hu
        (ih _ hlt_lk _ hfin_lk rfl (isCone_link_of_isCone hcone hu hvu))
        (ih _ hlt_dl _ hfin_dl rfl
          (isCone_deletion hcone (Finset.singleton_nonempty u)
            (Finset.mem_singleton.not.mpr hvu)))

/-- Every simplicial cone with finitely many faces is non-evasive. -/
theorem NonEvasive.of_isCone {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hcone : K.IsCone v) (hfin : K.faces.Finite) : K.NonEvasive :=
  nonEvasive_of_isCone_aux v K.faces.ncard K hfin rfl hcone

/-- Every nonempty simplex `simplex V` is non-evasive. -/
theorem nonEvasive_simplex {ι : Type*} [DecidableEq ι] {V : Finset ι} (hV : V.Nonempty) :
    (simplex V).NonEvasive := by
  obtain ⟨v, hv⟩ := hV
  exact NonEvasive.of_isCone (isCone_simplex hv) (finite_faces_simplex V)

end NonEvasiveBasic

section NonEvasiveHomology

/-- For any single vertex `v`, the intersection of `closedStar K {v}` and `deletion K {v}` is
`link K {v}`. -/
theorem closedStar_singleton_inf_deletion {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (v : ι) :
    closedStar K {v} ⊓ deletion K {v} = link K {v} := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_inf, mem_closedStar, mem_deletion, mem_link,
    Finset.singleton_subset_iff, Finset.disjoint_singleton_right]
  tauto

private lemma isZero_biprod_moduleCat {R : Type v} [Ring R]
    {X Y : ModuleCat.{max u v} R} (hX : Limits.IsZero X) (hY : Limits.IsZero Y) :
    Limits.IsZero (X ⊞ Y) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  have hfst : (Limits.biprod.fst : X ⊞ Y ⟶ X) = 0 := hX.eq_of_tgt _ _
  have hsnd : (Limits.biprod.snd : X ⊞ Y ⟶ Y) = 0 := hY.eq_of_tgt _ _
  rw [← Limits.biprod.total, hfst, hsnd, Limits.zero_comp, Limits.zero_comp, zero_add]

private lemma nonEvasive_congr_decidable {ι : Type*} {d₁ d₂ : DecidableEq ι}
    {P : PreAbstractSimplicialComplex ι} (h : @NonEvasive ι d₁ P) :
    @NonEvasive ι d₂ P := by
  rcases Subsingleton.elim d₁ d₂ with rfl
  exact h

/-- Every non-evasive simplicial precomplex has vanishing reduced simplicial homology in all
degrees over any unital ring `R`. -/
theorem NonEvasive.subsingleton_reducedSimplicialHomology {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.NonEvasive) (R : Type v) [Ring R] (d : ℕ) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.toActiveComplex R d) := by
  induction hK generalizing d with
  | point v =>
    have hcone : IsCone (PreAbstractSimplicialComplex.point v) v :=
      ⟨mem_point.mpr rfl, fun _ hσ ↦ by
        rw [mem_point.mp hσ, Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
        exact mem_point.mpr rfl⟩
    exact PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
      (PreAbstractSimplicialComplex.point v).toActiveComplex R
      (mem_toActiveComplex_insert_of_isCone hcone LinearOrder.toDecidableEq) d
  | @step M v hv hlink _ ih_link ih_del =>
    let A := closedStar M {v}
    let B := deletion M {v}
    have hAB_eq : A ⊓ B = link M {v} := closedStar_singleton_inf_deletion M v
    have hAuB_eq : A ⊔ B = M := closedStar_sup_deletion
    have hA_cone : IsCone A v := isCone_closedStar hv (Finset.mem_singleton_self v)
    have hA_sub : Subsingleton
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R d) :=
      PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        A.toActiveComplex R
        (mem_toActiveComplex_insert_of_isCone hA_cone LinearOrder.toDecidableEq) d
    have hB_sub : Subsingleton
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R d) :=
      ih_del d
    have hd_int : Subsingleton
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊓ B).toActiveComplex R d) := by
      rw [hAB_eq]
      exact ih_link d
    have hprev : (d = 0 ∧ (A ⊓ B).faces.Nonempty) ∨
        ∃ m, d = m + 1 ∧
          Subsingleton
            (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
              (A ⊓ B).toActiveComplex R m) := by
      cases d with
      | zero =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hAB_eq]
        exact Set.nonempty_iff_ne_empty.mpr fun hempty ↦
          hlink.ne_bot (eq_bot_iff.mpr fun σ hσ ↦
            Set.eq_empty_iff_forall_notMem.mp hempty σ hσ)
      | succ m =>
        refine Or.inr ⟨m, rfl, ?_⟩
        rw [hAB_eq]
        exact ih_link m
    have hiso := mayerVietorisReducedHomologyIsoRight A B R d hd_int hprev
    have hz : Limits.IsZero
        (ModuleCat.of R
            (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
              A.toActiveComplex R d) ⊞
          ModuleCat.of R
            (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
              B.toActiveComplex R d)) :=
      isZero_biprod_moduleCat
        (ModuleCat.isZero_iff_subsingleton.mpr hA_sub)
        (ModuleCat.isZero_iff_subsingleton.mpr hB_sub)
    rw [← hAuB_eq]
    exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso hiso.symm)

/-- Every non-evasive simplicial precomplex has vanishing order-free reduced Betti numbers in all
degrees over any division ring `𝔽`. -/
theorem NonEvasive.orderFreeReducedBetti_eq_zero {ι : Type u} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.NonEvasive)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d = 0 := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hK' : @NonEvasive ι LinearOrder.toDecidableEq K := nonEvasive_congr_decidable hK
  have hsub : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.toActiveComplex 𝔽 d) :=
    @NonEvasive.subsingleton_reducedSimplicialHomology ι _ K hK' 𝔽 _ d
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

private lemma activeComplex_eq_toActiveComplex {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    PaperLib.PreAbstractSimplicialComplex.activeComplex K = K.toActiveComplex :=
  AbstractSimplicialComplex.ext
    (Set.ext fun _ ↦
      PaperLib.PreAbstractSimplicialComplex.mem_activeComplex_iff.trans
        mem_toActiveComplex_iff.symm)

/-- Injective vertex relabeling preserves order-free reduced Betti numbers in every degree. -/
theorem orderFreeReducedBetti_map_of_injective {α β : Type u} [DecidableEq β]
    (L : PreAbstractSimplicialComplex α) {f : α → β} (hf : Function.Injective f)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (L.map f).toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L.toActiveComplex 𝔽 d := by
  let g : L.ActiveVertex → (L.map f).ActiveVertex :=
    fun v ↦ ⟨f v.1, mem_map_iff.mpr ⟨{v.1}, v.2, Finset.image_singleton f v.1⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h ↦ Subtype.ext (hf (Subtype.mk.inj h)), fun w ↦ ?_⟩
    obtain ⟨σ, hσL, hσw⟩ := mem_map_iff.mp w.2
    obtain ⟨v, hvσ⟩ := (L.isRelLowerSet_faces hσL).1
    have hfv : f v = w.1 := Finset.mem_singleton.mp (hσw ▸ Finset.mem_image_of_mem f hvσ)
    exact ⟨⟨v, singleton_mem_of_mem hσL hvσ⟩, Subtype.ext hfv⟩
  let e : L.ActiveVertex ≃ (L.map f).ActiveVertex := Equiv.ofBijective g hg
  refine (PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv e
    (fun σ ↦ ?_) 𝔽 d).symm
  have himg : (σ.map e.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (σ.map ⟨Subtype.val, Subtype.val_injective⟩).image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨f v.1, (g v).2⟩, ⟨v, hv, rfl⟩, rfl⟩
  rw [mem_toActiveComplex_iff, mem_toActiveComplex_iff, mem_map_iff]
  constructor
  · rintro ⟨τ, hτL, hτeq⟩
    rw [himg] at hτeq
    exact Finset.image_injective hf hτeq ▸ hτL
  · intro hσL
    exact ⟨σ.map ⟨Subtype.val, Subtype.val_injective⟩, hσL, himg.symm⟩

/-- For any finite-face nonempty precomplex `K` on a linearly ordered vertex type, its `d`-th
reduced Betti number equals the `d`-th order-free reduced Betti number of `K.toActiveComplex`. -/
theorem reducedBettiNumber_eq_orderFreeReducedBetti_of_ne_bot {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hne : K ≠ ⊥)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    K.reducedBettiNumber 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d := by
  have hact : PaperLib.PreAbstractSimplicialComplex.activeComplex K = K.toActiveComplex :=
    activeComplex_eq_toActiveComplex K
  cases d with
  | zero =>
    have hne_faces : K.faces.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hempty ↦
        hne (eq_bot_iff.mpr fun σ hσ ↦ Set.eq_empty_iff_forall_notMem.mp hempty σ hσ)
    obtain ⟨σ, hσ⟩ := hne_faces
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have _ : Nonempty K.ActiveVertex := ⟨⟨v, singleton_mem_of_mem hσ hv⟩⟩
    have hVfin : K.vertices.Finite := isFinite_iff_faces_finite.mpr hfin
    have _ : Finite K.ActiveVertex := hVfin.to_subtype
    have hadd := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one
      K.toActiveComplex 𝔽
    rw [reducedBettiNumber_zero]
    simp only [hne, ↓reduceIte]
    rw [hact, PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
    omega
  | succ m =>
    rw [reducedBettiNumber_succ, hact,
      ← PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ K.toActiveComplex 𝔽 m,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]

/-- Every nonnegative reduced Betti number of a non-evasive precomplex vanishes over any division
ring `𝔽`. -/
theorem NonEvasive.reducedBettiNumber_eq_zero {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.NonEvasive)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    K.reducedBettiNumber 𝔽 d = 0 := by
  rw [reducedBettiNumber_eq_orderFreeReducedBetti_of_ne_bot hK.finite_faces hK.ne_bot 𝔽 d]
  exact hK.orderFreeReducedBetti_eq_zero 𝔽 d

/-- Every non-evasive simplicial precomplex has total reduced Betti number `0` over any division
ring `𝔽`. -/
theorem NonEvasive.totalReducedBetti_eq_zero {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.NonEvasive)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    K.totalReducedBetti 𝔽 = 0 := by
  rw [totalReducedBetti_def, reducedBettiMinusOne_of_ne_bot hK.ne_bot, zero_add]
  simp only [hK.reducedBettiNumber_eq_zero 𝔽, finsum_zero]

end NonEvasiveHomology

/-! ### 2. Cone collapsibility and Welker's theorem on barycentric subdivisions -/

section Welker

/-- Every finite simplicial cone is collapsible. -/
theorem Collapsible.of_isCone {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {a : ι}
    (hcone : K.IsCone a) (hfin : K.faces.Finite) : K.Collapsible :=
  hcone.collapsible hfin

/-- Barycentric subdivision preserves finiteness of faces for simplicial precomplexes. -/
theorem finite_faces_barycentricSubdivision_of_finite {ι : Type*}
    {P : PreAbstractSimplicialComplex ι} (hfin : P.faces.Finite) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      P).toPreAbstractSimplicialComplex.faces.Finite := by
  have _ : Finite (TauCeti.SetLike.Face P) := hfin.to_subtype
  exact isFinite_iff_faces_finite.mp (Set.toFinite _)

/-- The barycentric subdivision of `P` is void (`= ⊥`) if and only if `P = ⊥`. -/
theorem barycentricSubdivision_eq_bot_iff {ι : Type*}
    {P : PreAbstractSimplicialComplex ι} :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      P).toPreAbstractSimplicialComplex = ⊥ ↔ P = ⊥ := by
  constructor
  · intro hbot
    refine eq_bot_iff.mpr fun σ hσ ↦ ?_
    have hmem : ({⟨σ, hσ⟩} : Finset (TauCeti.SetLike.Face P)) ∈
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          P).toPreAbstractSimplicialComplex :=
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision P).singleton_mem ⟨σ, hσ⟩
    rw [hbot] at hmem
    exact hmem
  · rintro rfl
    refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
    obtain ⟨x, _⟩ :=
      (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ).1
    exact x.2

private def hornPrecomplex {ι : Type*} (α β : Finset ι) (hcov : α ⋖ β) :
    PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ σ ⊂ β ∧ σ ≠ α}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, hσβ, hσα⟩
    refine ⟨hσne, fun {τ} hτσ hτne ↦ ⟨hτne, hτσ.trans_ssubset hσβ, ?_⟩⟩
    rintro rfl
    rcases eq_or_lt_of_le hτσ with rfl | hlt
    · exact hσα rfl
    · exact hcov.2 hlt hσβ

private lemma isCone_hornPrecomplex {ι : Type*} [DecidableEq ι]
    {α β : Finset ι} (hαne : α.Nonempty) (hcov : α ⋖ β)
    {a : ι} (haβ : a ∈ β) (haα : a ∉ α) (hβeq : insert a α = β) :
    (hornPrecomplex α β hcov).IsCone a := by
  refine isCone_iff_of_notMem.mpr ⟨?_, ?_⟩
  · refine ⟨Finset.singleton_nonempty a, ?_, fun h ↦ haα (h ▸ Finset.mem_singleton_self a)⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr haβ, fun h ↦ ?_⟩
    obtain ⟨x, hx⟩ := hαne
    have hxa : x = a := Finset.mem_singleton.mp (h ▸ hcov.1.subset hx)
    exact haα (hxa ▸ hx)
  · intro σ hσ haσ
    obtain ⟨_, hσβ, hσα⟩ := hσ
    refine ⟨Finset.insert_nonempty a σ, ?_, fun h ↦ haα (h ▸ Finset.mem_insert_self a σ)⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset haβ hσβ.subset, fun h ↦ ?_⟩
    have her : (insert a σ).erase a = (insert a α).erase a :=
      congrArg (·.erase a) (h.trans hβeq.symm)
    rw [Finset.erase_insert haσ, Finset.erase_insert haα] at her
    exact hσα her

private lemma welker_aux {ι : Type*} [DecidableEq ι] :
    ∀ n : ℕ, ∀ P : PreAbstractSimplicialComplex ι,
      P.faces.ncard = n → P.Collapsible →
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        P).toPreAbstractSimplicialComplex.NonEvasive := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hncard hP
    have hPfin : P.faces.Finite := hP.finite_faces
    obtain ⟨v, hcol⟩ := collapsible_iff.mp hP
    rcases hcol.eq_or_exists_head with rfl | ⟨Q, hPQ, hQv⟩
    · let b₀ : TauCeti.SetLike.Face (point v) := ⟨{v}, mem_point.mpr rfl⟩
      have hsd_eq :
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            (point v)).toPreAbstractSimplicialComplex = point b₀ := by
        refine SetLike.ext fun ρ ↦ ?_
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff', mem_point]
        constructor
        · rintro ⟨hρne, _⟩
          obtain ⟨x, hx⟩ := hρne
          refine Finset.eq_singleton_iff_unique_mem.mpr
            ⟨?_, fun y _ ↦ Subtype.ext (mem_point.mp y.2)⟩
          have hxb : x = b₀ := Subtype.ext (mem_point.mp x.2)
          exact hxb ▸ hx
        · rintro rfl
          exact ⟨Finset.singleton_nonempty b₀, fun σ hσ τ hτ ↦ by
            rw [Finset.mem_singleton.mp hσ, Finset.mem_singleton.mp hτ]
            exact Or.inl Subset.rfl⟩
      rw [hsd_eq]
      exact .point b₀
    · obtain ⟨α, β, hfree, hcov, hmemQ⟩ := hPQ.exists_pair
      have hαP : α ∈ P := hfree.lower_mem
      have hβP : β ∈ P := hfree.upper_mem
      have hαβ : α ⊂ β := hfree.lower_ssubset_upper
      obtain ⟨a, ha_sdiff⟩ := Finset.sdiff_nonempty.mpr hαβ.not_subset
      obtain ⟨haβ, haα⟩ := Finset.mem_sdiff.mp ha_sdiff
      have hβeq : insert a α = β := by
        have hins_sub : insert a α ⊆ β := Finset.insert_subset haβ hαβ.subset
        rcases eq_or_lt_of_le hins_sub with heq | hlt
        · exact heq
        · exact False.elim (hcov.2 (Finset.ssubset_insert haα) hlt)
      let K₀ := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        P).toPreAbstractSimplicialComplex
      let bα : TauCeti.SetLike.Face P := ⟨α, hαP⟩
      let bβ : TauCeti.SetLike.Face P := ⟨β, hβP⟩
      have hbα_ne_bβ : bα ≠ bβ := fun h ↦ hαβ.ne (congrArg Subtype.val h)
      have hbα_mem : ({bα} : Finset (TauCeti.SetLike.Face P)) ∈ K₀ :=
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision P).singleton_mem bα
      have hcone_lkα : (link K₀ {bα}).IsCone bβ := by
        refine ⟨?_, ?_⟩
        · refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty bβ,
            Finset.disjoint_singleton.mpr hbα_ne_bβ.symm, ?_⟩
          change ({bβ} ∪ {bα} : Finset (TauCeti.SetLike.Face P)) ∈
            TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision P
          rw [Finset.singleton_union,
            TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff]
          exact Or.inr hαβ.subset
        · intro ρ hρ
          obtain ⟨_, hdis, hρ_bα⟩ := mem_link_nonempty.mp hρ
          refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty bβ ρ,
            Finset.disjoint_insert_left.mpr
              ⟨Finset.mem_singleton.not.mpr hbα_ne_bβ.symm, hdis⟩, ?_⟩
          change (insert bβ ρ ∪ {bα} : Finset (TauCeti.SetLike.Face P)) ∈
            TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision P
          rw [Finset.insert_union]
          have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp
            hρ_bα).2
          have hsub_β : ∀ σ ∈ ρ ∪ {bα}, σ.1 ⊆ β := by
            intro σ hσ
            rcases hchain σ hσ bα (Finset.mem_union_right ρ (Finset.mem_singleton_self bα)) with
              hσα | hασ
            · exact hσα.trans hαβ.subset
            · rcases hfree.eq_lower_or_eq_upper σ.2 hασ with heq | heq
              · exact heq ▸ hαβ.subset
              · exact heq ▸ Subset.rfl
          rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
          refine ⟨Finset.insert_nonempty _ _, fun σ hσ τ hτ ↦ ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσ'
          · rcases Finset.mem_insert.mp hτ with rfl | hτ'
            · exact Or.inl Subset.rfl
            · exact Or.inr (hsub_β τ hτ')
          · rcases Finset.mem_insert.mp hτ with rfl | hτ'
            · exact Or.inl (hsub_β σ hσ')
            · exact hchain σ hσ' τ hτ'
      have hne_lkα : (link K₀ {bα}).NonEvasive :=
        NonEvasive.of_isCone hcone_lkα
          ((finite_faces_barycentricSubdivision_of_finite hPfin).subset link_le)
      let K₁ := deletion K₀ {bα}
      have hbβ_mem : ({bβ} : Finset (TauCeti.SetLike.Face P)) ∈ K₁ :=
        mem_deletion.mpr ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          P).singleton_mem bβ, Finset.singleton_subset_iff.not.mpr
            (Finset.mem_singleton.not.mpr hbα_ne_bβ)⟩
      let H := hornPrecomplex α β hcov
      have hHQ : H ≤ Q := fun σ ⟨hσne, hσβ, hσα⟩ ↦
        (hmemQ σ).mpr ⟨(P.isRelLowerSet_faces hβP).2 hσβ.subset hσne, hσα, hσβ.ne⟩
      have hQfin : Q.faces.Finite := hPfin.subset hPQ.le
      have hHfin : H.faces.Finite := hQfin.subset hHQ
      have hQlt : Q.faces.ncard < n := hncard ▸ hPQ.ncard_faces_lt hPfin
      have hHlt : H.faces.ncard < n := (Set.ncard_le_ncard hHQ hQfin).trans_lt hQlt
      have hHcol : H.Collapsible :=
        Collapsible.of_isCone
          (isCone_hornPrecomplex (P.isRelLowerSet_faces hαP).1 hcov haβ haα hβeq) hHfin
      have hsdH : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          H).toPreAbstractSimplicialComplex.NonEvasive := ih _ hHlt H rfl hHcol
      have hsdQ : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          Q).toPreAbstractSimplicialComplex.NonEvasive :=
        ih _ hQlt Q rfl (collapsible_iff.mpr ⟨v, hQv⟩)
      let jH : TauCeti.SetLike.Face H → TauCeti.SetLike.Face P :=
        fun σ ↦ ⟨σ.1, hPQ.le (hHQ σ.2)⟩
      have hjH : Function.Injective jH := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      have hmap_lkβ :
          ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            H).toPreAbstractSimplicialComplex).map jH = link K₁ {bβ} := by
        refine SetLike.ext fun ρ ↦ ?_
        rw [mem_map_iff, mem_link_nonempty]
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          obtain ⟨hτne, hτchain⟩ :=
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hτ
          refine ⟨hτne.image jH, ?_, ?_⟩
          · refine Finset.disjoint_singleton_right.mpr fun hmem ↦ ?_
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            exact x.2.2.1.ne (congrArg Subtype.val hx)
          · refine mem_deletion.mpr ⟨?_, ?_⟩
            · change (τ.image jH ∪ {bβ} : Finset (TauCeti.SetLike.Face P)) ∈
                TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision P
              rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
              refine ⟨(hτne.image jH).mono subset_union_left, fun u hu w hw ↦ ?_⟩
              rcases Finset.mem_union.mp hu with hu' | hu'
              · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'
                rcases Finset.mem_union.mp hw with hw' | hw'
                · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
                  exact hτchain x hx y hy
                · rw [Finset.mem_singleton.mp hw']
                  exact Or.inl x.2.2.1.subset
              · rw [Finset.mem_singleton.mp hu']
                rcases Finset.mem_union.mp hw with hw' | hw'
                · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw'
                  exact Or.inr y.2.2.1.subset
                · rw [Finset.mem_singleton.mp hw']
                  exact Or.inl Subset.rfl
            · rw [Finset.singleton_subset_iff]
              intro hmem
              rcases Finset.mem_union.mp hmem with hmem' | hmem'
              · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem'
                exact x.2.2.2 (congrArg Subtype.val hx)
              · exact hbα_ne_bβ (Finset.mem_singleton.mp hmem')
        · rintro ⟨hρne, hdis, hρK₁⟩
          obtain ⟨hρK₀, hbα_not⟩ := mem_deletion.mp hρK₁
          rw [Finset.singleton_subset_iff] at hbα_not
          have hbβ_not : bβ ∉ ρ := Finset.disjoint_singleton_right.mp hdis
          have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp
            hρK₀).2
          have hmemH : ∀ σ ∈ ρ, σ.1 ∈ H := by
            intro σ hσ
            have hcmp := hchain σ (Finset.mem_union_left _ hσ) bβ
              (Finset.mem_union_right _ (Finset.mem_singleton_self bβ))
            have hσss : σ.1 ⊂ β := by
              rcases hcmp with hle | hge
              · refine Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun heq ↦ hbβ_not ?_⟩
                have hσb : σ = bβ := Subtype.ext heq
                exact hσb ▸ hσ
              · exfalso
                have heq : σ.1 = β := hfree.upper_maximal σ.2 hge
                have hσb : σ = bβ := Subtype.ext heq
                exact hbβ_not (hσb ▸ hσ)
            refine ⟨(P.isRelLowerSet_faces σ.2).1, hσss, fun heq ↦ hbα_not ?_⟩
            have hσa : σ = bα := Subtype.ext heq
            exact Finset.mem_union_left _ (hσa ▸ hσ)
          let τ : Finset (TauCeti.SetLike.Face H) :=
            ρ.attach.image fun σ ↦ ⟨σ.1.1, hmemH σ.1 σ.2⟩
          refine ⟨τ, ?_, ?_⟩
          · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
              TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
            refine ⟨hρne.attach.image _, fun x hx y hy ↦ ?_⟩
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
            exact hchain u.1 (Finset.mem_union_left _ u.2) w.1 (Finset.mem_union_left _ w.2)
          · rw [Finset.image_image]
            have hfn : (jH ∘ fun σ : {s // s ∈ ρ} ↦ (⟨σ.1.1, hmemH σ.1 σ.2⟩ :
                TauCeti.SetLike.Face H)) = Subtype.val := rfl
            rw [hfn, Finset.attach_image_val]
      let jQ : TauCeti.SetLike.Face Q → TauCeti.SetLike.Face P :=
        fun σ ↦ ⟨σ.1, hPQ.le σ.2⟩
      have hjQ : Function.Injective jQ := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      have hmap_delβ :
          ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            Q).toPreAbstractSimplicialComplex).map jQ = deletion K₁ {bβ} := by
        refine SetLike.ext fun ρ ↦ ?_
        rw [mem_map_iff, mem_deletion, mem_deletion, Finset.singleton_subset_iff,
          Finset.singleton_subset_iff]
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          obtain ⟨hτne, hτchain⟩ :=
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hτ
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · change τ.image jQ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision P
            rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
            refine ⟨hτne.image jQ, fun u hu w hw ↦ ?_⟩
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
            exact hτchain x hx y hy
          · intro hmem
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            exact ((hmemQ x.1).mp x.2).2.1 (congrArg Subtype.val hx)
          · intro hmem
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            exact ((hmemQ x.1).mp x.2).2.2 (congrArg Subtype.val hx)
        · rintro ⟨⟨hρK₀, hbα_not⟩, hbβ_not⟩
          obtain ⟨hρne, hchain⟩ :=
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρK₀
          have hmemQ' : ∀ σ ∈ ρ, σ.1 ∈ Q := by
            intro σ hσ
            refine (hmemQ σ.1).mpr ⟨σ.2, fun heq ↦ hbα_not ?_, fun heq ↦ hbβ_not ?_⟩
            · have hσa : σ = bα := Subtype.ext heq
              exact hσa ▸ hσ
            · have hσb : σ = bβ := Subtype.ext heq
              exact hσb ▸ hσ
          let τ : Finset (TauCeti.SetLike.Face Q) :=
            ρ.attach.image fun σ ↦ ⟨σ.1.1, hmemQ' σ.1 σ.2⟩
          refine ⟨τ, ?_, ?_⟩
          · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
              TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
            refine ⟨hρne.attach.image _, fun x hx y hy ↦ ?_⟩
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
            exact hchain u.1 u.2 w.1 w.2
          · rw [Finset.image_image]
            have hfn : (jQ ∘ fun σ : {s // s ∈ ρ} ↦ (⟨σ.1.1, hmemQ' σ.1 σ.2⟩ :
                TauCeti.SetLike.Face Q)) = Subtype.val := rfl
            rw [hfn, Finset.attach_image_val]
      have hne_K₁ : K₁.NonEvasive :=
        .step bβ hbβ_mem (hmap_lkβ ▸ hsdH.map hjH) (hmap_delβ ▸ hsdQ.map hjQ)
      exact .step bα hbα_mem hne_lkα hne_K₁

/-- **Welker's theorem (1999)**: the barycentric subdivision of every collapsible simplicial
precomplex is non-evasive. -/
theorem Collapsible.nonEvasive_barycentricSubdivision {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} (hP : P.Collapsible) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      P).toPreAbstractSimplicialComplex.NonEvasive :=
  welker_aux P.faces.ncard P rfl hP

end Welker

/-! ### 3. Concrete benchmark witness on `Fin 3` -/

section Witness

private lemma not_nonEvasive_of_links_not_nonEvasive {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {u w : ι}
    (hu : ({u} : Finset ι) ∈ M) (hw : ({w} : Finset ι) ∈ M) (huw : u ≠ w)
    (hlk : ∀ v : ι, ({v} : Finset ι) ∈ M → ¬ (link M {v}).NonEvasive) :
    ¬ M.NonEvasive := by
  intro hne
  cases hne with
  | point z =>
    have huz : u = z := Finset.singleton_injective (mem_point.mp hu)
    have hwz : w = z := Finset.singleton_injective (mem_point.mp hw)
    exact huw (huz.trans hwz.symm)
  | step v hv hlink _ => exact hlk v hv hlink

/-- **Non-evasive vs. evasive benchmark witness (`Fin 3`)**: the edge `simplex {0, 1}` on `Fin 3`
and its barycentric subdivision are non-evasive, whereas the hollow triangle
`simplexBoundary Finset.univ` on `Fin 3` is not non-evasive. -/
theorem nonEvasive_fin3_witness :
    let Δ₁ : PreAbstractSimplicialComplex (Fin 3) := simplex {0, 1}
    let K : PreAbstractSimplicialComplex (Fin 3) :=
      simplexBoundary (Finset.univ : Finset (Fin 3))
    Δ₁.NonEvasive ∧
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ₁).toPreAbstractSimplicialComplex.NonEvasive ∧
    ¬ K.NonEvasive := by
  intro Δ₁ K
  refine ⟨nonEvasive_simplex (by decide),
    (collapsible_simplex (by decide)).nonEvasive_barycentricSubdivision, ?_⟩
  refine not_nonEvasive_of_links_not_nonEvasive (u := 0) (w := 1)
    (mem_simplexBoundary.mpr ⟨by decide, by decide⟩)
    (mem_simplexBoundary.mpr ⟨by decide, by decide⟩) (by decide) fun v _ ↦ ?_
  have hlk2 : ∀ x : Fin 3, ({x} : Finset (Fin 3)) ∈ link K {v} →
      ¬ (link (link K {v}) {x}).NonEvasive := by
    intro x _
    have hbot : link (link K {v}) {x} = ⊥ := by
      refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
      obtain ⟨hρne, hdisx, hρx⟩ := mem_link_nonempty.mp hρ
      obtain ⟨_, hdisv, hρxv⟩ := mem_link_nonempty.mp hρx
      obtain ⟨_, hss⟩ := mem_simplexBoundary.mp hρxv
      have hx_not : x ∉ ρ := Finset.disjoint_singleton_right.mp hdisx
      have hv_not : v ∉ ρ ∪ {x} := Finset.disjoint_singleton_right.mp hdisv
      have hcard : 3 ≤ ((ρ ∪ {x}) ∪ {v}).card := by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem hv_not,
          Finset.union_singleton, Finset.card_insert_of_notMem hx_not]
        have := Finset.card_pos.mpr hρne
        omega
      have hlt : ((ρ ∪ {x}) ∪ {v}).card < 3 := by
        simpa using Finset.card_lt_card hss
      omega
    rw [hbot]
    exact not_nonEvasive_bot
  fin_cases v
  · exact not_nonEvasive_of_links_not_nonEvasive (u := 1) (w := 2)
      (mem_link_nonempty.mpr
        ⟨by decide, by decide, mem_simplexBoundary.mpr ⟨by decide, by decide⟩⟩)
      (mem_link_nonempty.mpr
        ⟨by decide, by decide, mem_simplexBoundary.mpr ⟨by decide, by decide⟩⟩)
      (by decide) hlk2
  · exact not_nonEvasive_of_links_not_nonEvasive (u := 0) (w := 2)
      (mem_link_nonempty.mpr
        ⟨by decide, by decide, mem_simplexBoundary.mpr ⟨by decide, by decide⟩⟩)
      (mem_link_nonempty.mpr
        ⟨by decide, by decide, mem_simplexBoundary.mpr ⟨by decide, by decide⟩⟩)
      (by decide) hlk2
  · exact not_nonEvasive_of_links_not_nonEvasive (u := 0) (w := 1)
      (mem_link_nonempty.mpr
        ⟨by decide, by decide, mem_simplexBoundary.mpr ⟨by decide, by decide⟩⟩)
      (mem_link_nonempty.mpr
        ⟨by decide, by decide, mem_simplexBoundary.mpr ⟨by decide, by decide⟩⟩)
      (by decide) hlk2

end Witness

end PreAbstractSimplicialComplex
