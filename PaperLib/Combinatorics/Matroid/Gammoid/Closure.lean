module

public import PaperLib.Combinatorics.Matroid.Gammoid.Defs
public import PaperLib.Combinatorics.MatroidRelaxation.Basic

/-!
# Minor, Duality, Direct-Sum, and 2-Sum Closure of Gammoids

This module shows that `PaperLib.Matroid.IsGammoid` contains all finite transversal, empty,
loopy, and free matroids as well as all matroids on at most three elements, and is closed under
isomorphism, restriction, deletion, contraction, minors, duality, disjoint direct sums, and
2-sums.

## Main declarations

- `PaperLib.Matroid.Iso.isGammoid_iff`, `PaperLib.Matroid.IsIso.isGammoid_iff`,
  `PaperLib.Matroid.isGammoid_transversalMatroid`, `PaperLib.Matroid.isGammoid_emptyOn`,
  `PaperLib.Matroid.isGammoid_loopyOn`, `PaperLib.Matroid.isGammoid_freeOn`.
- `PaperLib.Matroid.IsGammoid.restrict`, `PaperLib.Matroid.IsGammoid.delete`,
  `PaperLib.Matroid.IsGammoid.contractElem`, `PaperLib.Matroid.IsGammoid.contract`,
  `PaperLib.Matroid.IsGammoid.of_isMinor`, `PaperLib.Matroid.IsGammoid.of_hasIsoMinor`.
- `PaperLib.Matroid.IsGammoid.dual`, `PaperLib.Matroid.isGammoid_dual_iff`,
  `PaperLib.Matroid.isGammoid_of_ncard_le_three`,
  `PaperLib.Matroid.isMinorClosedClass_isGammoid`,
  `PaperLib.Matroid.isDualClosedClass_isGammoid`.
- `PaperLib.Matroid.IsGammoid.disjointSum`, `PaperLib.Matroid.IsGammoid.twoSum`,
  `PaperLib.Matroid.exists_isGammoid_twoSum_nontrivial`.

## References

- H. Perfect, *Applications of Menger's graph theorem*, Journal of Mathematical Analysis and
  Applications, 22(1) (1968), 96–111, `doi:10.1016/0022-247x(68)90163-7`.
- T. H. Brylawski, *A Combinatorial Model for Series-Parallel Networks*, Transactions of the
  American Mathematical Society (1971), `doi:10.1090/s0002-9947-1971-0288039-7`.
- J. H. Mason, *On a Class of Matroids Arising From Paths in Graphs*, Proceedings of the London
  Mathematical Society, s3-25(1) (1972), 55–74, `doi:10.1112/plms/s3-25.1.55`.
- A. W. Ingleton and M. J. Piff, *Gammoids and transversal matroids*, Journal of Combinatorial
  Theory, Series B, 15(1) (1973), 51–68, `doi:10.1016/0095-8956(73)90031-2`.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011),
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid
open PaperLib.Digraph (IsLinkedInto)

/-! ### 1. Isomorphism Invariance and Basic Gammoid Constructions -/

section BasicConstructions

/-- Bundled matroid isomorphisms preserve `PaperLib.Matroid.IsGammoid`. -/
theorem Iso.isGammoid_iff {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    IsGammoid M ↔ IsGammoid N :=
  ⟨fun ⟨V, hfin, D, E, T, hIso⟩ ↦ ⟨V, hfin, D, E, T, IsIso.trans ⟨e.symm⟩ hIso⟩,
   fun ⟨V, hfin, D, E, T, hIso⟩ ↦ ⟨V, hfin, D, E, T, IsIso.trans ⟨e⟩ hIso⟩⟩

/-- Propositional matroid isomorphism (`Matroid.IsIso`) preserves
`PaperLib.Matroid.IsGammoid`. -/
theorem IsIso.isGammoid_iff {α β : Type*} {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    IsGammoid M ↔ IsGammoid N :=
  let ⟨e⟩ := h; Iso.isGammoid_iff e

private noncomputable def isoOfGroundEmbedding {α β : Type*} {M : Matroid α} {N : Matroid β}
    (f : M.E → β) (hf_inj : Injective f) (hrange : range f = N.E)
    (hindep : ∀ I ⊆ M.E, M.Indep I ↔ N.Indep (f '' ((↑) ⁻¹' I))) : M.Iso N :=
  let hmem (y : N.E) : ∃ x : M.E, f x = y.1 := mem_range.mp (hrange.symm.subset y.2)
  Iso.ofForallIndep ⟨fun x ↦ ⟨f x, hrange.subset (mem_range_self x)⟩, fun y ↦ (hmem y).choose,
    fun x ↦ hf_inj (hmem ⟨f x, hrange.subset (mem_range_self x)⟩).choose_spec,
    fun y ↦ Subtype.ext (hmem y).choose_spec⟩ fun I ↦ by
      rw [hindep _ (Subtype.coe_image_subset M.E I), Subtype.val_injective.preimage_image I,
        ← image_comp]; rfl

private lemma iso_image_singleton {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {x : α} (hx : x ∈ M.E) : e.image {x} = {(e.toEquiv ⟨x, hx⟩).1} := by
  ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congrArg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

/-- Every transversal matroid on a finite ground set indexed by a finite type is a gammoid. -/
theorem isGammoid_transversalMatroid {α ι : Type*} [Finite ι] {E : Set α} (hE : E.Finite)
    (A : ι → Set α) : IsGammoid (transversalMatroid E A) := by
  have : Finite E := hE.to_subtype
  let D : Digraph (E ⊕ ι) :=
    ⟨fun u v ↦ ∃ (x : E) (i : ι), u = Sum.inl x ∧ v = Sum.inr i ∧ (x : α) ∈ A i⟩
  let fEmb : (transversalMatroid E A).E → E ⊕ ι := fun x ↦ Sum.inl ⟨x.1, x.2⟩
  have hf_inj : Injective fEmb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))
  have hrange : range fEmb = (gammoid D (range Sum.inl) (range Sum.inr)).E := by
    ext u; simp only [gammoid_ground, fEmb, mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.1, x.2⟩, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x.1, x.2⟩, hx⟩⟩
  refine (IsIso.isGammoid_iff ⟨isoOfGroundEmbedding fEmb hf_inj hrange fun I hIE ↦ ?_⟩).mpr
    (IsGammoid.of_gammoid D _ _)
  rw [transversalMatroid_ground] at hIE
  have hsubE' : fEmb '' ((↑) ⁻¹' I) ⊆ range Sum.inl := by rintro _ ⟨x, _, rfl⟩; exact ⟨_, rfl⟩
  rw [transversalMatroid_indep_iff, gammoid_indep_iff, and_iff_right hIE, and_iff_right hsubE']
  let eI : I ≃ ↑(fEmb '' ((↑) ⁻¹' I)) :=
    (⟨fun x ↦ ⟨⟨x.1, hIE x.2⟩, x.2⟩, fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      I ≃ ↑((↑) ⁻¹' I : Set (transversalMatroid E A).E)).trans (Equiv.Set.image fEmb _ hf_inj)
  have hsymm (y : ↑(fEmb '' ((↑) ⁻¹' I))) : y.1 = Sum.inl ⟨(eI.symm y).1, hIE (eI.symm y).2⟩ :=
    (congrArg Subtype.val (eI.apply_symm_apply y)).symm
  refine ⟨fun ⟨φ, hφ_inj, hφ_mem⟩ ↦ ⟨fun y ↦ ⟨Sum.inr (φ (eI.symm y)), ⟨_, rfl⟩⟩,
    fun y ↦ [y.1, Sum.inr (φ (eI.symm y))], fun y ↦ ⟨⟨by simp,
      List.nodup_cons.mpr ⟨by simp [hsymm y], List.nodup_singleton _⟩,
      List.isChain_cons_cons.mpr ⟨⟨⟨(eI.symm y).1, hIE (eI.symm y).2⟩, φ (eI.symm y), hsymm y,
        rfl, hφ_mem _⟩, List.isChain_singleton _⟩⟩, rfl, rfl⟩,
    fun y₁ y₂ hy w hw₁ hw₂ ↦ ?_⟩, fun ⟨f, P, hP, hdisj⟩ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with hEq | hEq
    exacts [hy (Subtype.ext hEq), Sum.inl_ne_inr (hsymm y₁ ▸ hEq),
      Sum.inr_ne_inl (hsymm y₂ ▸ hEq), hy (eI.symm.injective (hφ_inj (Sum.inr.inj hEq)))]
  · have hstep (x : I) : ∃ i : ι, (f (eI x)).1 = Sum.inr i ∧ (x : α) ∈ A i := by
      obtain ⟨⟨hne, _, hch⟩, hhd, hlt⟩ := hP (eI x); obtain ⟨i, hi⟩ := (f (eI x)).2
      rcases hlist : P (eI x) with _ | ⟨u, _ | ⟨v, _ | ⟨w, _⟩⟩⟩
      · exact (hne hlist).elim
      · rw [hlist] at hhd hlt; exact (Sum.inl_ne_inr
          ((Option.some.inj hhd).symm.trans ((Option.some.inj hlt).trans hi.symm))).elim
      · rw [hlist] at hhd hlt hch
        obtain ⟨x', j, hux', hvj, hmem⟩ := (List.isChain_cons_cons.mp hch).1
        exact ⟨i, hi.symm, (Sum.inr.inj (hvj.symm.trans ((Option.some.inj hlt).trans hi.symm))) ▸
          (congrArg Subtype.val (Sum.inl.inj (hux'.symm.trans (Option.some.inj hhd)))) ▸ hmem⟩
      · rw [hlist] at hch; obtain ⟨⟨_, _, _, hvj, _⟩, h₂⟩ := List.isChain_cons_cons.mp hch
        obtain ⟨_, _, hvx'', _, _⟩ := (List.isChain_cons_cons.mp h₂).1
        exact (Sum.inr_ne_inl (hvj.symm.trans hvx'')).elim
    refine ⟨fun x ↦ (hstep x).choose, fun x₁ x₂ h12 ↦ by_contra fun hne ↦ ?_,
      fun x ↦ (hstep x).choose_spec.2⟩
    have hfEq : (f (eI x₁)).1 = (f (eI x₂)).1 :=
      ((hstep x₁).choose_spec.1.trans (congrArg Sum.inr h12)).trans (hstep x₂).choose_spec.1.symm
    exact hdisj (fun h ↦ hne (eI.injective h)) (List.mem_of_getLast? (hP (eI x₁)).getLast?_eq)
      (hfEq ▸ List.mem_of_getLast? (hP (eI x₂)).getLast?_eq)

/-- The empty matroid on any ambient type is a gammoid. -/
theorem isGammoid_emptyOn (α : Type*) : IsGammoid (emptyOn α) :=
  (ext_indep (by simp) fun _ hI ↦ by
    obtain rfl : _ = ∅ := subset_empty_iff.mp (by simpa using hI); simp :
    emptyOn α = transversalMatroid (∅ : Set α) (Empty.elim : Empty → Set α)) ▸
    isGammoid_transversalMatroid finite_empty _

/-- Every loopy matroid on a finite ground set is a gammoid. -/
theorem isGammoid_loopyOn {α : Type*} {E : Set α} (hE : E.Finite) : IsGammoid (loopyOn E) :=
  (ext_indep (by simp) fun I (hI : I ⊆ E) ↦ by
    rw [loopyOn_indep_iff, transversalMatroid_indep_iff, and_iff_right hI]
    exact ⟨fun h ↦ h ▸ isPartialTransversal_empty _,
      fun ⟨f, _, _⟩ ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ (f ⟨x, hx⟩).elim⟩ :
    loopyOn E = transversalMatroid E (Empty.elim : Empty → Set α)) ▸
    isGammoid_transversalMatroid hE _

/-- Every free matroid on a finite ground set is a gammoid. -/
theorem isGammoid_freeOn {α : Type*} {E : Set α} (hE : E.Finite) : IsGammoid (freeOn E) := by
  have : Finite E := hE.to_subtype
  exact (ext_indep (by simp) fun I (hI : I ⊆ E) ↦ by
    rw [freeOn_indep_iff, transversalMatroid_indep_iff, and_iff_right hI, iff_true_intro hI,
      true_iff]
    exact ⟨fun x ↦ ⟨x.1, hI x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h), fun _ ↦ rfl⟩ :
    freeOn E = transversalMatroid E (fun x : E ↦ {(x : α)})) ▸ isGammoid_transversalMatroid hE _

end BasicConstructions

/-! ### 2. Restriction, Deletion, Contraction, Minor, and Duality Closure -/

section MinorAndDuality

private lemma nodup_chain_avoid_sink {V : Type*} {D : Digraph V} {B : Set V} {c : V}
    (hout : ∀ w, ¬ D.Adj c w) {L : List V} {b : V} (hb : b ∈ B \ {c}) (hne : L ≠ [])
    (hch : L.IsChain D.Adj) (hlt : L.getLast? = some b) :
    L.IsChain (fun u v ↦ D.Adj u v ∧ u ≠ c ∧ v ≠ c) := by
  have hc_not : c ∉ L := fun hm ↦ by
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hm
    by_cases hi1 : i + 1 < L.length
    · exact hout _ (hiv ▸ (List.isChain_iff_getElem.mp hch) i hi1)
    · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlt
      exact hb.2 (hlt.symm.trans ((show L[i] = L[L.length - 1]'_ by congr 1; omega).symm.trans hiv))
  exact List.isChain_iff_getElem.mpr fun i hi ↦ ⟨List.isChain_iff_getElem.mp hch i hi,
    fun h ↦ hc_not (h ▸ List.getElem_mem (Nat.lt_of_succ_lt hi)),
    fun h ↦ hc_not (h ▸ List.getElem_mem hi)⟩

private lemma isLinkedInto_insert_sink_iff {V : Type*} {D : Digraph V} {B₀ I : Set V} {c₀ : V}
    (hcB : c₀ ∈ B₀) (hcI : c₀ ∉ I) (hout : ∀ w, ¬ D.Adj c₀ w) :
    IsLinkedInto D (insert c₀ I) B₀ ↔
      IsLinkedInto (⟨fun u v ↦ D.Adj u v ∧ u ≠ c₀ ∧ v ≠ c₀⟩ : Digraph V) I (B₀ \ {c₀}) := by
  constructor
  · rintro ⟨f, P, hP, hdisj⟩
    let cSub : ↑(insert c₀ I) := ⟨c₀, mem_insert c₀ I⟩
    have hcP : P cSub = [c₀] := by
      obtain ⟨⟨hne, _, hch⟩, hhd, _⟩ := hP cSub
      rcases hlist : P cSub with _ | ⟨u, _ | ⟨w, _⟩⟩
      · exact (hne hlist).elim
      · rw [hlist] at hhd; exact congrArg (· :: []) (Option.some.inj hhd)
      · rw [hlist] at hhd hch; obtain rfl : u = c₀ := Option.some.inj hhd
        exact (hout w (List.isChain_cons_cons.mp hch).1).elim
    let xIn (x : I) : ↑(insert c₀ I) := ⟨x.1, mem_insert_of_mem c₀ x.2⟩
    have hc_not (x : I) : c₀ ∉ P (xIn x) := fun hm ↦
      hdisj (fun h ↦ hcI (Subtype.mk.inj (show xIn x = cSub from h) ▸ x.2)) hm (hcP ▸ by simp)
    have hfB (x : I) : (f (xIn x)).1 ∈ B₀ \ {c₀} := ⟨(f (xIn x)).2, fun hfc ↦ hc_not x
      ((mem_singleton_iff.mp hfc) ▸ List.mem_of_getLast? (hP (xIn x)).getLast?_eq)⟩
    refine ⟨fun x ↦ ⟨(f (xIn x)).1, hfB x⟩, fun x ↦ P (xIn x), fun x ↦
      let ⟨⟨hne, hnd, hch⟩, hhd, hlt⟩ := hP (xIn x)
      ⟨⟨hne, hnd, nodup_chain_avoid_sink hout (hfB x) hne hch hlt⟩, hhd, hlt⟩,
      fun _ _ hxy ↦ hdisj fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))⟩
  · rintro ⟨f, P, hP, hdisj⟩
    have hc_not (x : I) : c₀ ∉ P x := fun hm ↦ by
      obtain ⟨⟨hne, _, hch⟩, hhd, _⟩ := hP x; obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hm
      cases i with
      | zero => rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hhd
                exact hcI ((hiv.symm.trans hhd) ▸ x.2)
      | succ k => exact ((List.isChain_iff_getElem.mp hch) k hi).2.2 hiv
    classical
    let xOut {x : ↑(insert c₀ I)} (hx : x.1 ≠ c₀) : I :=
      ⟨x.1, (mem_insert_iff.mp x.2).resolve_left hx⟩
    refine ⟨fun x ↦ if hx : x.1 = c₀ then ⟨c₀, hcB⟩ else ⟨(f (xOut hx)).1, (f (xOut hx)).2.1⟩,
      fun x ↦ if hx : x.1 = c₀ then [c₀] else P (xOut hx), fun x ↦ ?_, fun x y hxy w hwx hwy ↦ ?_⟩
    · by_cases hx : x.1 = c₀; · simp [hx]
      · simp only [hx, ↓reduceDIte]; obtain ⟨⟨hne, hnd, hch⟩, hhd, hlt⟩ := hP (xOut hx)
        exact ⟨⟨hne, hnd, hch.imp (fun _ _ h ↦ h.1)⟩, hhd, hlt⟩
    · by_cases hx : x.1 = c₀ <;> by_cases hy : y.1 = c₀ <;>
        simp only [hx, hy, ↓reduceDIte, List.mem_singleton] at hwx hwy
      exacts [hxy (Subtype.ext (hx.trans hy.symm)), hc_not _ (hwx ▸ hwy),
        hc_not _ (hwy ▸ hwx), hdisj (fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))) hwx hwy]

/-- Restricting a gammoid to any subset of its ground set yields a gammoid. -/
theorem IsGammoid.restrict {α : Type*} {M : Matroid α} (hM : IsGammoid M) {R : Set α}
    (hR : R ⊆ M.E) : IsGammoid (M ↾ R) :=
  let ⟨_, _, D, _, T, ⟨e⟩⟩ := hM
  (Iso.isGammoid_iff (e.restrict hR)).mpr (restrict_restrict_eq (strictGammoid D T)
    (e.image_subset_ground R) ▸ IsGammoid.of_gammoid D _ T)

/-- Deleting any subset from a gammoid yields a gammoid. -/
theorem IsGammoid.delete {α : Type*} {M : Matroid α} (hM : IsGammoid M) (D : Set α) :
    IsGammoid (M ＼ D) := delete_eq_restrict M D ▸ IsGammoid.restrict hM sdiff_subset

/-- Contracting a single element in a gammoid yields a gammoid. -/
theorem IsGammoid.contractElem {α : Type*} {M : Matroid α} (hM : IsGammoid M) (c : α) :
    IsGammoid (M ／ {c}) := by
  by_cases hcE : c ∈ M.E
  · rcases M.isLoop_or_isNonloop c with hloop | hnl
    · exact contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hloop) ▸
        IsGammoid.delete hM {c}
    · obtain ⟨V, _, D, E, T, ⟨e⟩⟩ := hM
      let c₀ : V := (e.toEquiv ⟨c, hcE⟩).1; have hc₀E : c₀ ∈ E := (e.toEquiv ⟨c, hcE⟩).2
      have himg_c : e.image {c} = {c₀} := iso_image_singleton e hcE
      have hc₀_ind : (gammoid D E T).Indep {c₀} := himg_c ▸
        (e.indep_image_iff (singleton_subset_iff.mpr hcE)).mpr (indep_singleton.mpr hnl)
      obtain ⟨B₀, hB₀, hc₀B₀⟩ :=
        (strictGammoid_indep_iff.mpr (gammoid_indep_iff.mp hc₀_ind).2).exists_isBase_superset
      obtain ⟨D', hout, hSG_eq⟩ := exists_digraph_strictGammoid_eq_of_isBase hB₀
      have hgam_eq : gammoid D E T = gammoid D' E B₀ := by rw [gammoid_def, gammoid_def, hSG_eq]
      let D'' : Digraph V := ⟨fun u v ↦ D'.Adj u v ∧ u ≠ c₀ ∧ v ≠ c₀⟩
      have hcon_eq : (gammoid D' E B₀) ／ {c₀} = gammoid D'' (E \ {c₀}) (B₀ \ {c₀}) :=
        ext_indep (by simp) fun I hI ↦ by
          rw [contract_ground, gammoid_ground] at hI
          have hc₀I : c₀ ∉ I := fun h ↦ (hI h).2 rfl
          rw [(hgam_eq ▸ hc₀_ind : (gammoid D' E B₀).Indep {c₀}).contract_indep_iff,
            disjoint_singleton_right, union_singleton, gammoid_indep_iff, gammoid_indep_iff,
            and_iff_right hc₀I, and_iff_right (insert_subset hc₀E (hI.trans sdiff_subset)),
            and_iff_right hI]
          exact isLinkedInto_insert_sink_iff (hc₀B₀ rfl) hc₀I (hout c₀ (hc₀B₀ rfl))
      rw [Iso.isGammoid_iff (by simpa [himg_c] using e.contract (singleton_subset_iff.mpr hcE) :
        (M ／ {c}).Iso ((gammoid D E T) ／ {c₀})), hgam_eq, hcon_eq]
      exact IsGammoid.of_gammoid D'' _ _
  · rw [← contract_inter_ground_eq, singleton_inter_eq_empty.mpr hcE, contract_empty]; exact hM

/-- Contracting any subset in a gammoid yields a gammoid. -/
theorem IsGammoid.contract {α : Type*} {M : Matroid α} (hM : IsGammoid M) (C : Set α) :
    IsGammoid (M ／ C) := by
  rw [← contract_inter_ground_eq]
  refine Set.Finite.induction_on (motive := fun s _ ↦ IsGammoid (M ／ s)) (C ∩ M.E)
    ((IsGammoid.finite hM).ground_finite.subset inter_subset_right) (by simpa using hM)
    fun _ _ ih ↦ ?_
  rw [← singleton_union, union_comm, ← contract_contract]; exact IsGammoid.contractElem ih _

/-- Every minor of a gammoid is a gammoid. -/
theorem IsGammoid.of_isMinor {α : Type*} {M N : Matroid α} (hNM : N ≤m M) (hM : IsGammoid M) :
    IsGammoid N :=
  let ⟨C, D, _, _, _, hEq⟩ := hNM.exists_eq_contract_delete_disjoint
  hEq ▸ IsGammoid.delete (IsGammoid.contract hM C) D

/-- Every isomorphic minor of a gammoid is a gammoid. -/
theorem IsGammoid.of_hasIsoMinor {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hM : IsGammoid M) (hNM : M.HasIsoMinor N) : IsGammoid N :=
  let ⟨_, hM', hIso⟩ := hNM; (IsIso.isGammoid_iff hIso).mp (IsGammoid.of_isMinor hM' hM)

/-- The dual of every gammoid is a gammoid. -/
theorem IsGammoid.dual {α : Type*} {M : Matroid α} (hM : IsGammoid M) : IsGammoid M✶ := by
  obtain ⟨V, _, D, E, T, ⟨e⟩⟩ := hM
  rw [Iso.isGammoid_iff e.dual, show gammoid D E T = (strictGammoid D T) ＼ Eᶜ by
      rw [gammoid_def, delete_eq_restrict, strictGammoid_ground]; simp [compl_eq_univ_sdiff],
    dual_delete, strictGammoid_eq_dual_transversalMatroid, dual_dual]
  exact IsGammoid.contract (isGammoid_transversalMatroid finite_univ (ingletonPiffFamily D T)) Eᶜ

/-- A matroid is a gammoid if and only if its dual is a gammoid. -/
@[simp] theorem isGammoid_dual_iff {α : Type*} {M : Matroid α} : IsGammoid M✶ ↔ IsGammoid M :=
  ⟨fun h ↦ M.dual_dual ▸ IsGammoid.dual h, IsGammoid.dual⟩

/-- Gammoids form a minor-closed class in every universe. -/
theorem isMinorClosedClass_isGammoid.{u} :
    IsMinorClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ IsGammoid M) :=
  fun hNM hM ↦ IsGammoid.of_hasIsoMinor hM hNM

/-- Gammoids form a dual-closed class on finite matroids in every universe. -/
theorem isDualClosedClass_isGammoid.{u} :
    IsDualClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ IsGammoid M) :=
  fun _ hM ↦ IsGammoid.dual hM

private lemma isGammoid_of_rank_eq_one {α : Type*} {M : Matroid α} [M.Finite]
    (hr : M.rank = 1) : IsGammoid M :=
  (ext_indep (by simp) fun I hIE ↦ by
    rw [transversalMatroid_indep_iff, and_iff_right hIE]
    refine ⟨fun hI ↦ ?_, fun ⟨f, hf_inj, hf_mem⟩ ↦ ?_⟩
    · rcases eq_empty_or_nonempty I with rfl | ⟨e, heI⟩; · exact isPartialTransversal_empty _
      · have hle : I.ncard ≤ 1 := by have := M.rk_le_rank I; rwa [hI.rk_eq_ncard, hr] at this
        obtain rfl : I = {e} := (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr heI)
          (by simpa using hle) hI.finite).symm
        exact ⟨fun _ ↦ (), fun x y _ ↦ Subtype.ext ((mem_singleton_iff.mp x.2).trans
          (mem_singleton_iff.mp y.2).symm), fun x ↦ (mem_singleton_iff.mp x.2).symm ▸
            ⟨(indep_singleton.mp hI).mem_ground, indep_singleton.mp hI⟩⟩
    · rcases eq_empty_or_nonempty I with rfl | ⟨e, heI⟩; · exact M.empty_indep
      · have hIe : I = {e} := eq_singleton_iff_unique_mem.mpr ⟨heI, fun x hxI ↦
          congrArg Subtype.val (hf_inj (Subsingleton.elim (f ⟨x, hxI⟩) (f ⟨e, heI⟩)))⟩
        rw [hIe, indep_singleton]; exact (hf_mem ⟨e, heI⟩).2 :
    M = transversalMatroid M.E (fun _ : Unit ↦ {e ∈ M.E | M.IsNonloop e})) ▸
    isGammoid_transversalMatroid M.ground_finite _

/-- Every finite matroid on at most three elements is a gammoid. -/
theorem isGammoid_of_ncard_le_three {α : Type*} {M : Matroid α} [M.Finite]
    (hcard : M.E.ncard ≤ 3) : IsGammoid M := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hr_le : M.rank ≤ M.E.ncard :=
    hB.ncard_eq_rank ▸ ncard_le_ncard hB.subset_ground M.ground_finite
  by_cases hr0 : M.rank = 0
  · exact (eq_loopyOn_iff_eRank.mpr ⟨by rw [← M.cast_rank_eq, hr0]; rfl, rfl⟩ :
      M = loopyOn M.E) ▸ isGammoid_loopyOn M.ground_finite
  · by_cases hrE : M.rank = M.E.ncard
    · exact (eq_freeOn_iff.mpr ⟨rfl, (eq_of_subset_of_ncard_le hB.subset_ground
        (hB.ncard_eq_rank ▸ hrE.ge) M.ground_finite) ▸ hB.indep⟩ : M = freeOn M.E) ▸
        isGammoid_freeOn M.ground_finite
    · by_cases hr1 : M.rank = 1
      · exact isGammoid_of_rank_eq_one hr1
      · have := M.rank_add_dual_rank
        exact isGammoid_dual_iff.mp (isGammoid_of_rank_eq_one (by omega))

end MinorAndDuality

/-! ### 3. Disjoint Sum and 2-Sum Closure -/

section SumsAndConnections

private def glueDigraph {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p₁ : V₁) (p₂ : V₂) :
    Digraph (V₁ ⊕ V₂) :=
  ⟨fun u v ↦ match u, v with
    | Sum.inl u₁, Sum.inl v₁ => D₁.Adj u₁ v₁ | Sum.inl u₁, Sum.inr v₂ => u₁ = p₁ ∧ v₂ = p₂
    | Sum.inr u₂, Sum.inr v₂ => D₂.Adj u₂ v₂ | Sum.inr _, Sum.inl _ => False⟩

private lemma inl_mem_union_image {V₁ V₂ : Type*} {A : Set V₁} {B : Set V₂} {u : V₁} :
    Sum.inl u ∈ Sum.inl '' A ∪ Sum.inr '' B ↔ u ∈ A := by simp

private lemma inr_mem_union_image {V₁ V₂ : Type*} {A : Set V₁} {B : Set V₂} {v : V₂} :
    Sum.inr v ∈ Sum.inl '' A ∪ Sum.inr '' B ↔ v ∈ B := by simp

private lemma chain_of_closed {V W : Type*} {D' : Digraph W} {D : Digraph V} {g : V → W}
    (hg : Injective g) (hcl : ∀ u w, D'.Adj (g u) w → ∃ v, g v = w ∧ D.Adj u v) :
    ∀ {L : List W} {x : V}, L.IsChain D'.Adj → L.head? = some (g x) →
      ∃ L₀ : List V, L = L₀.map g ∧ L₀.IsChain D.Adj
  | [], _, _, h => by simp at h
  | [a], x, _, hhd => by
    obtain rfl : a = g x := Option.some.inj hhd; exact ⟨[x], rfl, List.isChain_singleton x⟩
  | a :: b :: rest', x, hch, hhd => by
    obtain rfl : a = g x := Option.some.inj hhd
    obtain ⟨hab, hch'⟩ := List.isChain_cons_cons.mp hch; obtain ⟨y, rfl, hxy⟩ := hcl x b hab
    obtain ⟨L₀, hEq, hch₀⟩ := chain_of_closed hg hcl hch' rfl
    rcases L₀ with _ | ⟨y', L₀'⟩; · simp at hEq
    · obtain rfl : y = y' := hg (List.cons.inj hEq).1
      exact ⟨x :: y :: L₀', by simpa using hEq, List.isChain_cons_cons.mpr ⟨hxy, hch₀⟩⟩

private lemma unpack_mapped_path {V W : Type*} {D' : Digraph W} {D : Digraph V} {g : V → W}
    (hg : Injective g) {P : List W} {x z : V}
    (hpath : P ≠ [] ∧ P.Nodup ∧ P.IsChain D'.Adj ∧ P.head? = some (g x) ∧ P.getLast? = some (g z))
    (hL : ∃ L : List V, P = L.map g ∧ L.IsChain D.Adj) :
    ∃ L : List V, P = L.map g ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain D.Adj ∧
      L.head? = some x ∧ L.getLast? = some z := by
  obtain ⟨L, hEq, hch⟩ := hL; obtain ⟨hne, hnd, _, hhd, hlt⟩ := hpath
  have hLne : L ≠ [] := fun h ↦ hne (by simp [hEq, h])
  rw [hEq, List.nodup_map_iff hg] at hnd
  rw [hEq, List.head?_map, List.head?_eq_some_head hLne] at hhd
  rw [hEq, List.getLast?_map, List.getLast?_eq_some_getLast hLne] at hlt
  exact ⟨L, hEq, hLne, hnd, hch,
    (List.head?_eq_some_head hLne).trans (congrArg some (hg (Option.some.inj hhd))),
    (List.getLast?_eq_some_getLast hLne).trans (congrArg some (hg (Option.some.inj hlt)))⟩

private lemma extract_closed_path {V W : Type*} {D' : Digraph W} {D : Digraph V} {g : V → W}
    (hg : Injective g) (hcl : ∀ u w, D'.Adj (g u) w → ∃ v, g v = w ∧ D.Adj u v)
    {I₀ T₀ : Set V} {S T : Set W} (hI : ∀ x ∈ I₀, g x ∈ S) (hT : ∀ v, g v ∈ T → v ∈ T₀)
    {f : S → T} {P : S → List W}
    (hP : ∀ z, D'.IsDirectedPathFromTo (P z) z.1 (f z).1) (x : I₀) :
    ∃ (t : T₀) (L₀ : List V), P ⟨g x.1, hI x.1 x.2⟩ = L₀.map g ∧
      D.IsDirectedPathFromTo L₀ x.1 t.1 := by
  let sx : S := ⟨g x.1, hI x.1 x.2⟩
  obtain ⟨L₀, hEq, hch₀⟩ := chain_of_closed hg hcl (hP sx).1.isChain (hP sx).head?_eq
  have hLne : L₀ ≠ [] := fun h ↦ (hP sx).1.ne_nil (by simp [hEq, h])
  have hlt_t : (P sx).getLast? = some (g (L₀.getLast hLne)) := by
    rw [hEq, List.getLast?_map, List.getLast?_eq_some_getLast hLne]; rfl
  obtain ⟨L, hLEq, hLne', hLnd, hLch, hLhd, hLlt⟩ := unpack_mapped_path hg
    ⟨(hP sx).1.ne_nil, (hP sx).1.nodup, (hP sx).1.isChain, (hP sx).head?_eq, hlt_t⟩
    ⟨L₀, hEq, hch₀⟩
  exact ⟨⟨_, hT _ ((Option.some.inj (hlt_t.symm.trans (hP sx).getLast?_eq)) ▸ (f sx).2)⟩,
    L, hLEq, ⟨hLne', hLnd, hLch⟩, hLhd, hLlt⟩

private lemma isLinkedInto_of_closed {V W : Type*} {D' : Digraph W} {D : Digraph V} {g : V → W}
    (hg : Injective g) (hcl : ∀ u w, D'.Adj (g u) w → ∃ v, g v = w ∧ D.Adj u v)
    {I₀ T₀ : Set V} {S T : Set W} (hI : ∀ x ∈ I₀, g x ∈ S) (hT : ∀ v, g v ∈ T → v ∈ T₀)
    (h : IsLinkedInto D' S T) : IsLinkedInto D I₀ T₀ :=
  let ⟨_, _, hP, hdisj⟩ := h; let hex := extract_closed_path hg hcl hI hT hP
  ⟨fun x ↦ (hex x).choose, fun x ↦ (hex x).choose_spec.choose,
    fun x ↦ (hex x).choose_spec.choose_spec.2, fun x y hxy _ hwx hwy ↦
      hdisj (fun h ↦ hxy (Subtype.ext (hg (Subtype.mk.inj h))))
        ((hex x).choose_spec.choose_spec.1 ▸ List.mem_map_of_mem hwx)
        ((hex y).choose_spec.choose_spec.1 ▸ List.mem_map_of_mem hwy)⟩

private def sumDigraph {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    Digraph (V₁ ⊕ V₂) :=
  ⟨fun u v ↦ match u, v with
    | Sum.inl u₁, Sum.inl v₁ => D₁.Adj u₁ v₁ | Sum.inr u₂, Sum.inr v₂ => D₂.Adj u₂ v₂
    | _, _ => False⟩

private lemma isLinkedInto_sumDigraph_of_parts {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {I₁ T₁ : Set V₁} {I₂ T₂ : Set V₂}
    (h₁ : IsLinkedInto D₁ I₁ T₁) (h₂ : IsLinkedInto D₂ I₂ T₂) :
    IsLinkedInto (sumDigraph D₁ D₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂)
      (Sum.inl '' T₁ ∪ Sum.inr '' T₂) := by
  obtain ⟨f₁, P₁, hP₁, hdisj₁⟩ := h₁; obtain ⟨f₂, P₂, hP₂, hdisj₂⟩ := h₂
  refine ⟨fun ⟨z, hz⟩ ↦ match z, hz with
      | Sum.inl u₁, hz => ⟨Sum.inl (f₁ ⟨u₁, by simpa using hz⟩).1, by simp⟩
      | Sum.inr u₂, hz => ⟨Sum.inr (f₂ ⟨u₂, by simpa using hz⟩).1, by simp⟩,
    fun ⟨z, hz⟩ ↦ match z, hz with
      | Sum.inl u₁, hz => (P₁ ⟨u₁, by simpa using hz⟩).map Sum.inl
      | Sum.inr u₂, hz => (P₂ ⟨u₂, by simpa using hz⟩).map Sum.inr,
    fun ⟨z, hz⟩ ↦ ?_, fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hne w hw₁ hw₂ ↦ ?_⟩
  · cases z with
    | inl u₁ => obtain ⟨⟨hne₁, hnd₁, hch₁⟩, hhd₁, hlt₁⟩ := hP₁ ⟨u₁, by simpa using hz⟩
                exact ⟨⟨by simp [hne₁], hnd₁.map Sum.inl_injective,
                  by rw [List.isChain_map]; exact hch₁⟩, by simp [hhd₁], by simp [hlt₁]⟩
    | inr u₂ => obtain ⟨⟨hne₂, hnd₂, hch₂⟩, hhd₂, hlt₂⟩ := hP₂ ⟨u₂, by simpa using hz⟩
                exact ⟨⟨by simp [hne₂], hnd₂.map Sum.inr_injective,
                  by rw [List.isChain_map]; exact hch₂⟩, by simp [hhd₂], by simp [hlt₂]⟩
  · cases z₁ <;> cases z₂ <;> simp only [List.mem_map] at hw₁ hw₂
    · obtain ⟨_, ha₁, h₁⟩ := hw₁; obtain ⟨_, hb₁, h₂⟩ := hw₂
      exact hdisj₁ (fun h ↦ hne (Subtype.ext (congrArg Sum.inl (Subtype.mk.inj h))))
        ha₁ ((Sum.inl.inj (h₁.trans h₂.symm)) ▸ hb₁)
    · exact hw₁.elim fun _ ⟨_, h₁⟩ ↦ hw₂.elim fun _ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
    · exact hw₁.elim fun _ ⟨_, h₁⟩ ↦ hw₂.elim fun _ ⟨_, h₂⟩ ↦ Sum.inr_ne_inl (h₁.trans h₂.symm)
    · obtain ⟨_, ha₂, h₁⟩ := hw₁; obtain ⟨_, hb₂, h₂⟩ := hw₂
      exact hdisj₂ (fun h ↦ hne (Subtype.ext (congrArg Sum.inr (Subtype.mk.inj h))))
        ha₂ ((Sum.inr.inj (h₁.trans h₂.symm)) ▸ hb₂)

private lemma glueDigraph_chain_inl_split {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {p₁ : V₁} {p₂ : V₂} :
    ∀ {L : List (V₁ ⊕ V₂)} {u₁ : V₁}, L.IsChain (glueDigraph D₁ D₂ p₁ p₂).Adj →
      L.head? = some (Sum.inl u₁) →
      (∃ L₁ : List V₁, L = L₁.map Sum.inl ∧ L₁.IsChain D₁.Adj) ∨
      ∃ (L₁ : List V₁) (L₂ : List V₂),
        L = L₁.map Sum.inl ++ L₂.map Sum.inr ∧ L₁ ≠ [] ∧ L₁.IsChain D₁.Adj ∧
        L₁.getLast? = some p₁ ∧ L₂ ≠ [] ∧ L₂.IsChain D₂.Adj ∧ L₂.head? = some p₂
  | [], _, _, h => by simp at h
  | a :: rest, u₁, hch, hhd => by
    obtain rfl : a = Sum.inl u₁ := Option.some.inj hhd
    rcases rest with _ | ⟨b₁ | b₂, rest'⟩
    · exact Or.inl ⟨[u₁], rfl, List.isChain_singleton u₁⟩
    · obtain ⟨hab, hch'⟩ := List.isChain_cons_cons.mp hch
      rcases glueDigraph_chain_inl_split hch' rfl with
        ⟨L₁, hEq, hch₁⟩ | ⟨L₁, L₂, hEq, hne₁, hch₁, hlt₁, hne₂, hch₂, hhd₂⟩
      · rcases L₁ with _ | ⟨c₁, L₁'⟩; · simp at hEq
        · obtain rfl : b₁ = c₁ := Sum.inl.inj (List.cons.inj hEq).1
          exact Or.inl ⟨u₁ :: b₁ :: L₁', by simpa using hEq, List.isChain_cons_cons.mpr ⟨hab, hch₁⟩⟩
      · rcases L₁ with _ | ⟨c₁, L₁'⟩; · exact (hne₁ rfl).elim
        · obtain rfl : b₁ = c₁ := Sum.inl.inj (List.cons.inj (by simpa using hEq)).1
          exact Or.inr ⟨u₁ :: b₁ :: L₁', L₂, by simp [hEq], by simp,
            List.isChain_cons_cons.mpr ⟨hab, hch₁⟩, by simpa [List.getLast?_cons_cons] using hlt₁,
            hne₂, hch₂, hhd₂⟩
    · obtain ⟨⟨rfl, rfl⟩, hch'⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨L₂, hEq, hch₂⟩ := chain_of_closed Sum.inr_injective
        (fun _ w hw ↦ by cases w with | inl _ => exact hw.elim | inr v => exact ⟨v, rfl, hw⟩)
        hch' rfl
      rcases L₂ with _ | ⟨c₂, L₂'⟩; · simp at hEq
      · obtain rfl : c₂ = b₂ := (Sum.inr.inj (List.cons.inj hEq).1).symm
        exact Or.inr ⟨[u₁], c₂ :: L₂', by simpa using hEq, by simp, List.isChain_singleton u₁, rfl,
          by simp, hch₂, rfl⟩

private lemma glueDigraph_chain_inl_target_inl {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} {p₁ : V₁} {p₂ : V₂} {B₁ : Set V₁} {L : List (V₁ ⊕ V₂)} {x b₁ : V₁}
    (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain (glueDigraph D₁ D₂ p₁ p₂).Adj)
    (hhd : L.head? = some (Sum.inl x)) (hlt : L.getLast? = some (Sum.inl b₁))
    (hb₁ : b₁ ∈ B₁ \ {p₁}) :
    ∃ (b : ↑(B₁ \ {p₁})) (L₁ : List V₁), L = L₁.map Sum.inl ∧ L₁ ≠ [] ∧ L₁.Nodup ∧
      L₁.IsChain D₁.Adj ∧ L₁.head? = some x ∧ L₁.getLast? = some b.1 := by
  rcases glueDigraph_chain_inl_split hch hhd with hch₁ | ⟨_, L₂, hEq, _, _, _, hne₂, _, _⟩
  · exact ⟨⟨b₁, hb₁⟩, unpack_mapped_path Sum.inl_injective ⟨hne, hnd, hch, hhd, hlt⟩ hch₁⟩
  · rw [hEq, List.getLast?_append_of_ne_nil _ (by simp [hne₂]), List.getLast?_map,
      List.getLast?_eq_some_getLast hne₂] at hlt; exact (Sum.inr_ne_inl (Option.some.inj hlt)).elim

private lemma glueDigraph_chain_inl_target_inr {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} {p₁ : V₁} {p₂ : V₂} {L : List (V₁ ⊕ V₂)} {x : V₁} {t₂ : V₂}
    (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain (glueDigraph D₁ D₂ p₁ p₂).Adj)
    (hhd : L.head? = some (Sum.inl x)) (hlt : L.getLast? = some (Sum.inr t₂)) :
    ∃ (L₁ : List V₁) (L₂ : List V₂), L = L₁.map Sum.inl ++ L₂.map Sum.inr ∧
      L₁ ≠ [] ∧ L₁.Nodup ∧ L₁.IsChain D₁.Adj ∧ L₁.head? = some x ∧ L₁.getLast? = some p₁ ∧
      L₂ ≠ [] ∧ L₂.Nodup ∧ L₂.IsChain D₂.Adj ∧ L₂.head? = some p₂ ∧ L₂.getLast? = some t₂ := by
  rcases glueDigraph_chain_inl_split hch hhd with
    ⟨L₁, hEq, _⟩ | ⟨L₁, L₂, hEq, hne₁, hch₁, hlt₁, hne₂, hch₂, hhd₂⟩
  · have hne₁ : L₁ ≠ [] := fun h ↦ hne (by simp [hEq, h])
    rw [hEq, List.getLast?_map, List.getLast?_eq_some_getLast hne₁] at hlt
    exact (Sum.inl_ne_inr (Option.some.inj hlt)).elim
  · rw [hEq] at hnd hhd hlt
    rw [List.head?_append_of_ne_nil _ (by simp [hne₁]), List.head?_map,
      List.head?_eq_some_head hne₁] at hhd
    rw [List.getLast?_append_of_ne_nil _ (by simp [hne₂]), List.getLast?_map,
      List.getLast?_eq_some_getLast hne₂] at hlt
    exact ⟨L₁, L₂, hEq, hne₁,
      (List.nodup_map_iff Sum.inl_injective).mp (List.nodup_append.mp hnd).1, hch₁,
      (List.head?_eq_some_head hne₁).trans (congrArg some (Sum.inl.inj (Option.some.inj hhd))),
      hlt₁, hne₂, (List.nodup_map_iff Sum.inr_injective).mp (List.nodup_append.mp hnd).2.1,
      hch₂, hhd₂, (List.getLast?_eq_some_getLast hne₂).trans
        (congrArg some (Sum.inr.inj (Option.some.inj hlt)))⟩

private lemma glueDigraph_inl_mem_of_target_inr {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} {p₁ : V₁} {p₂ : V₂} {L : List (V₁ ⊕ V₂)} {x : V₁} {t₂ : V₂}
    (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain (glueDigraph D₁ D₂ p₁ p₂).Adj)
    (hhd : L.head? = some (Sum.inl x)) (hlt : L.getLast? = some (Sum.inr t₂)) :
    Sum.inl p₁ ∈ L :=
  let ⟨_, _, hEq, _, _, _, _, hL₁lt, _, _, _, _, _⟩ :=
    glueDigraph_chain_inl_target_inr hne hnd hch hhd hlt
  hEq ▸ List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getLast? hL₁lt))

private lemma glueDigraph_concat_valid {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {p₁ : V₁} {p₂ : V₂} {L₁ : List V₁} {L₂ : List V₂} {x₁ : V₁} {t₂ : V₂}
    (hne₁ : L₁ ≠ []) (hnd₁ : L₁.Nodup) (hch₁ : L₁.IsChain D₁.Adj) (hhd₁ : L₁.head? = some x₁)
    (hlt₁ : L₁.getLast? = some p₁) (hne₂ : L₂ ≠ []) (hnd₂ : L₂.Nodup) (hch₂ : L₂.IsChain D₂.Adj)
    (hhd₂ : L₂.head? = some p₂) (hlt₂ : L₂.getLast? = some t₂) :
    (glueDigraph D₁ D₂ p₁ p₂).IsDirectedPathFromTo (L₁.map Sum.inl ++ L₂.map Sum.inr)
      (Sum.inl x₁) (Sum.inr t₂) :=
  ⟨⟨by simp [hne₁], List.nodup_append.mpr ⟨hnd₁.map Sum.inl_injective, hnd₂.map Sum.inr_injective,
      fun _ ha _ hb hab ↦ (List.mem_map.mp ha).elim fun _ ⟨_, ha'⟩ ↦
        (List.mem_map.mp hb).elim fun _ ⟨_, hb'⟩ ↦ Sum.inl_ne_inr (ha'.trans (hab.trans hb'.symm))⟩,
    List.isChain_append.mpr ⟨by rw [List.isChain_map]; exact hch₁,
      by rw [List.isChain_map]; exact hch₂, fun _ ha _ hb ↦ by
        rw [List.getLast?_map, hlt₁] at ha; rw [List.head?_map, hhd₂] at hb
        exact (Option.some.inj ha).symm ▸ (Option.some.inj hb).symm ▸ ⟨rfl, rfl⟩⟩⟩,
   by rw [List.head?_append_of_ne_nil _ (by simp [hne₁]), List.head?_map, hhd₁]; rfl,
   by rw [List.getLast?_append_of_ne_nil _ (by simp [hne₂]), List.getLast?_map, hlt₂]; rfl⟩

private lemma glueDigraph_link_of_inr_ins {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {p₁ : V₁} {p₂ : V₂} {B₁ I₁ : Set V₁} {T₂ I₂ : Set V₂} (hp₂I : p₂ ∉ I₂)
    (hlink₁ : IsLinkedInto D₁ I₁ B₁) (hlink₂_ins : IsLinkedInto D₂ (insert p₂ I₂) T₂) :
    IsLinkedInto (glueDigraph D₁ D₂ p₁ p₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂)
      (Sum.inl '' (B₁ \ {p₁}) ∪ Sum.inr '' T₂) := by
  classical
  obtain ⟨f₁, P₁, hP₁, hdisj₁⟩ := hlink₁; obtain ⟨f₂, P₂, hP₂, hdisj₂⟩ := hlink₂_ins
  let p₂Sub : ↑(insert p₂ I₂) := ⟨p₂, mem_insert p₂ I₂⟩
  let S : Set (V₁ ⊕ V₂) := Sum.inl '' I₁ ∪ Sum.inr '' I₂
  let f : S → ↑(Sum.inl '' (B₁ \ {p₁}) ∪ Sum.inr '' T₂) := fun ⟨z, hz⟩ ↦ match z, hz with
    | Sum.inl u₁, hz => let x₁ : I₁ := ⟨u₁, inl_mem_union_image.mp hz⟩
      if hp : (f₁ x₁).1 = p₁ then ⟨Sum.inr (f₂ p₂Sub).1, inr_mem_union_image.mpr (f₂ p₂Sub).2⟩
      else ⟨Sum.inl (f₁ x₁).1, inl_mem_union_image.mpr ⟨(f₁ x₁).2, hp⟩⟩
    | Sum.inr u₂, hz =>
      ⟨Sum.inr (f₂ ⟨u₂, mem_insert_of_mem p₂ (inr_mem_union_image.mp hz)⟩).1,
       inr_mem_union_image.mpr (f₂ _).2⟩
  let P : S → List (V₁ ⊕ V₂) := fun ⟨z, hz⟩ ↦ match z, hz with
    | Sum.inl u₁, hz => let x₁ : I₁ := ⟨u₁, inl_mem_union_image.mp hz⟩
      if (f₁ x₁).1 = p₁ then (P₁ x₁).map Sum.inl ++ (P₂ p₂Sub).map Sum.inr else (P₁ x₁).map Sum.inl
    | Sum.inr u₂, hz => (P₂ ⟨u₂, mem_insert_of_mem p₂ (inr_mem_union_image.mp hz)⟩).map Sum.inr
  refine ⟨f, P, fun ⟨z, hz⟩ ↦ ?_, fun z₁ z₂ hne w hw₁ hw₂ ↦ ?_⟩
  · cases z with
    | inl u₁ =>
      let x₁ : I₁ := ⟨u₁, inl_mem_union_image.mp hz⟩
      obtain ⟨⟨hne₁, hnd₁, hch₁⟩, hhd₁, hlt₁⟩ := hP₁ x₁
      by_cases hp : (f₁ x₁).1 = p₁
      · obtain ⟨⟨hne₂, hnd₂, hch₂⟩, hhd₂, hlt₂⟩ := hP₂ p₂Sub
        rw [show P ⟨Sum.inl u₁, hz⟩ = (P₁ x₁).map Sum.inl ++ (P₂ p₂Sub).map Sum.inr from
            ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
          show (f ⟨Sum.inl u₁, hz⟩).1 = Sum.inr (f₂ p₂Sub).1 by simp [f, x₁, hp]]
        exact glueDigraph_concat_valid hne₁ hnd₁ hch₁ hhd₁ (hp ▸ hlt₁) hne₂ hnd₂ hch₂ hhd₂ hlt₂
      · rw [show P ⟨Sum.inl u₁, hz⟩ = (P₁ x₁).map Sum.inl from
            ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
          show (f ⟨Sum.inl u₁, hz⟩).1 = Sum.inl (f₁ x₁).1 by simp [f, x₁, hp]]
        exact ⟨⟨by simp [hne₁], hnd₁.map Sum.inl_injective, by rw [List.isChain_map]; exact hch₁⟩,
          by rw [List.head?_map, hhd₁]; rfl, by rw [List.getLast?_map, hlt₁]; rfl⟩
    | inr u₂ =>
      obtain ⟨⟨hne₂, hnd₂, hch₂⟩, hhd₂, hlt₂⟩ :=
        hP₂ ⟨u₂, mem_insert_of_mem p₂ (inr_mem_union_image.mp hz)⟩
      exact ⟨⟨by simp [P, hne₂], hnd₂.map Sum.inr_injective, by rw [List.isChain_map]; exact hch₂⟩,
        by dsimp [P]; rw [List.head?_map, hhd₂]; rfl,
        by dsimp [P, f]; rw [List.getLast?_map, hlt₂]; rfl⟩
  · cases w with
    | inl a =>
      have hm_inl {z : S} (hw : Sum.inl a ∈ P z) :
          ∃ (u₁ : V₁) (hu₁ : u₁ ∈ I₁), z.1 = Sum.inl u₁ ∧ a ∈ P₁ ⟨u₁, hu₁⟩ := by
        rcases z with ⟨u₁ | u₂, hz⟩
        · refine ⟨u₁, inl_mem_union_image.mp hz, rfl, ?_⟩
          dsimp only [P] at hw; split_ifs at hw
          · rcases List.mem_append.mp hw with h | h
            · exact (List.mem_map.mp h).elim fun _ ⟨hm, hEq⟩ ↦ Sum.inl.inj hEq ▸ hm
            · exact (List.mem_map.mp h).elim fun _ ⟨_, hEq⟩ ↦ (Sum.inr_ne_inl hEq).elim
          · exact (List.mem_map.mp hw).elim fun _ ⟨hm, hEq⟩ ↦ Sum.inl.inj hEq ▸ hm
        · simp only [P, List.mem_map, reduceCtorEq, and_false, exists_false] at hw
      obtain ⟨u₁, _, hz₁_eq, ha₁⟩ := hm_inl hw₁; obtain ⟨v₁, _, hz₂_eq, ha₂⟩ := hm_inl hw₂
      exact hdisj₁ (fun h ↦ hne (Subtype.ext (hz₁_eq.trans
        ((congrArg Sum.inl (Subtype.mk.inj h)).trans hz₂_eq.symm)))) ha₁ ha₂
    | inr b =>
      let idx : S → ↑(insert p₂ I₂) := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl _, _ => p₂Sub
        | Sum.inr u₂, hz => ⟨u₂, mem_insert_of_mem p₂ (inr_mem_union_image.mp hz)⟩
      have hm_inr (z : S) (hw : Sum.inr b ∈ P z) : b ∈ P₂ (idx z) ∧
          ∀ (u₁ : V₁) (hu₁ : u₁ ∈ I₁), z.1 = Sum.inl u₁ → (f₁ ⟨u₁, hu₁⟩).1 = p₁ := by
        rcases z with ⟨u₁ | u₂, hz⟩
        · dsimp only [P, idx] at hw ⊢; split_ifs at hw with hp
          · rcases List.mem_append.mp hw with h | h
            · exact (List.mem_map.mp h).elim fun _ ⟨_, hEq⟩ ↦ (Sum.inl_ne_inr hEq).elim
            · exact (List.mem_map.mp h).elim fun _ ⟨hm, hEq⟩ ↦
                ⟨Sum.inr.inj hEq ▸ hm, fun _ _ h₁ ↦ Sum.inl.inj h₁ ▸ hp⟩
          · simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hw
        · simp only [P, List.mem_map, Sum.inr.injEq, exists_eq_right] at hw
          exact ⟨hw, fun _ _ hEq ↦ (Sum.inr_ne_inl hEq).elim⟩
      by_cases hidx : idx z₁ = idx z₂
      · rcases z₁ with ⟨u₁ | u₂, hz₁⟩ <;> rcases z₂ with ⟨v₁ | v₂, hz₂⟩
        · exact hdisj₁ (fun h ↦ hne (Subtype.ext (congrArg Sum.inl (Subtype.mk.inj h))))
            (((hm_inr ⟨Sum.inl u₁, hz₁⟩ hw₁).2 u₁ (inl_mem_union_image.mp hz₁) rfl) ▸
              List.mem_of_getLast? (hP₁ _).getLast?_eq)
            (((hm_inr ⟨Sum.inl v₁, hz₂⟩ hw₂).2 v₁ (inl_mem_union_image.mp hz₂) rfl) ▸
              List.mem_of_getLast? (hP₁ _).getLast?_eq)
        exacts [hp₂I ((Subtype.mk.inj hidx).symm ▸ inr_mem_union_image.mp hz₂),
          hp₂I ((Subtype.mk.inj hidx) ▸ inr_mem_union_image.mp hz₁),
          hne (Subtype.ext (congrArg Sum.inr (Subtype.mk.inj hidx)))]
      · exact hdisj₂ hidx (hm_inr z₁ hw₁).1 (hm_inr z₂ hw₂).1

private lemma isLinkedInto_glueDigraph_iff {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {p₁ : V₁} {p₂ : V₂} {B₁ I₁ : Set V₁} {T₂ I₂ : Set V₂}
    (hp₁B : p₁ ∈ B₁) (hout : ∀ w, ¬ D₁.Adj p₁ w) (hp₁I : p₁ ∉ I₁) (hp₂I : p₂ ∉ I₂) :
    IsLinkedInto (glueDigraph D₁ D₂ p₁ p₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂)
      (Sum.inl '' (B₁ \ {p₁}) ∪ Sum.inr '' T₂) ↔
      IsLinkedInto D₁ I₁ B₁ ∧ IsLinkedInto D₂ I₂ T₂ ∧
        (IsLinkedInto D₁ (insert p₁ I₁) B₁ ∨ IsLinkedInto D₂ (insert p₂ I₂) T₂) := by
  classical
  let D := glueDigraph D₁ D₂ p₁ p₂; let S : Set (V₁ ⊕ V₂) := Sum.inl '' I₁ ∪ Sum.inr '' I₂
  constructor
  · intro h
    have hcl₂ : ∀ u w, D.Adj (Sum.inr u) w → ∃ v, Sum.inr v = w ∧ D₂.Adj u v :=
      fun _ w hw ↦ by cases w with | inl _ => exact hw.elim | inr v => exact ⟨v, rfl, hw⟩
    have hlink₂ := isLinkedInto_of_closed Sum.inr_injective hcl₂
      (fun _ ↦ inr_mem_union_image.mpr) (fun _ ↦ inr_mem_union_image.mp) h
    obtain ⟨f, P, hP, hdisj⟩ := h
    have hR := extract_closed_path (D' := D) (D := D₂) Sum.inr_injective hcl₂
      (fun _ ↦ inr_mem_union_image.mpr) (fun _ ↦ inr_mem_union_image.mp) hP
    have hbot (x : I₁) (hno : ∀ t₂ ∈ T₂, (f ⟨Sum.inl x.1, inl_mem_union_image.mpr x.2⟩).1 ≠
        Sum.inr t₂) : ∃ (b₁ : ↑(B₁ \ {p₁})) (L₁ : List V₁),
          P ⟨Sum.inl x.1, inl_mem_union_image.mpr x.2⟩ = L₁.map Sum.inl ∧ L₁ ≠ [] ∧ L₁.Nodup ∧
          L₁.IsChain D₁.Adj ∧ L₁.head? = some x.1 ∧ L₁.getLast? = some b₁.1 := by
      let sx : S := ⟨Sum.inl x.1, inl_mem_union_image.mpr x.2⟩
      rcases (f sx).2 with ⟨b₁, hb₁, hbEq⟩ | ⟨t₂, ht₂, ht⟩
      · exact glueDigraph_chain_inl_target_inl (hP sx).1.ne_nil (hP sx).1.nodup (hP sx).1.isChain
          (hP sx).head?_eq (hbEq ▸ (hP sx).getLast?_eq) hb₁
      · exact (hno t₂ ht₂ ht.symm).elim
    by_cases hcross : ∃ x : I₁, ∃ t₂ ∈ T₂,
        (f ⟨Sum.inl x.1, inl_mem_union_image.mpr x.2⟩).1 = Sum.inr t₂
    · obtain ⟨x₀, t₂₀, ht₂₀, hfx₀⟩ := hcross
      let sx₀ : S := ⟨Sum.inl x₀.1, inl_mem_union_image.mpr x₀.2⟩
      obtain ⟨L₁₀, L₂₀, hEq₀, hL₁₀ne, hL₁₀nd, hL₁₀ch, hL₁₀hd, hL₁₀lt,
        hL₂₀ne, hL₂₀nd, hL₂₀ch, hL₂₀hd, hL₂₀lt⟩ := glueDigraph_chain_inl_target_inr
          (hP sx₀).1.ne_nil (hP sx₀).1.nodup (hP sx₀).1.isChain (hP sx₀).head?_eq
          (hfx₀ ▸ (hP sx₀).getLast?_eq)
      have hp₁_x₀ := glueDigraph_inl_mem_of_target_inr (hP sx₀).1.ne_nil (hP sx₀).1.nodup
        (hP sx₀).1.isChain (hP sx₀).head?_eq (hfx₀ ▸ (hP sx₀).getLast?_eq)
      have hother (x : I₁) (hne : x ≠ x₀) := hbot x fun t₂ _ ht ↦
        hdisj (fun h ↦ hne (Subtype.ext (Sum.inl.inj (Subtype.mk.inj h))))
          (glueDigraph_inl_mem_of_target_inr
            (hP ⟨Sum.inl x.1, inl_mem_union_image.mpr x.2⟩).1.ne_nil
            (hP _).1.nodup (hP _).1.isChain (hP _).head?_eq (ht ▸ (hP _).getLast?_eq)) hp₁_x₀
      have hmP₁ (z : I₁) {v : V₁}
          (hv : v ∈ (if hz : z = x₀ then L₁₀ else (hother z hz).choose_spec.choose)) :
          Sum.inl v ∈ P ⟨Sum.inl z.1, inl_mem_union_image.mpr z.2⟩ := by
        by_cases hz : z = x₀ <;> simp only [hz, ↓reduceDIte] at hv
        · subst hz; exact hEq₀ ▸ List.mem_append_left _ (List.mem_map_of_mem hv)
        · exact (hother z hz).choose_spec.choose_spec.1 ▸ List.mem_map_of_mem hv
      let uSub {y : ↑(insert p₂ I₂)} (hy : y.1 ≠ p₂) : I₂ :=
        ⟨y.1, (mem_insert_iff.mp y.2).resolve_left hy⟩
      have hmP₂ (y : ↑(insert p₂ I₂)) {v : V₂}
          (hv : v ∈ (if hy : y.1 = p₂ then L₂₀ else (hR (uSub hy)).choose_spec.choose)) :
          Sum.inr v ∈ P (if hy : y.1 = p₂ then sx₀
            else ⟨Sum.inr (uSub hy).1, inr_mem_union_image.mpr (uSub hy).2⟩) := by
        by_cases hy : y.1 = p₂ <;> simp only [hy, ↓reduceDIte] at hv ⊢
        · exact hEq₀ ▸ List.mem_append_right _ (List.mem_map_of_mem hv)
        · exact (hR (uSub hy)).choose_spec.choose_spec.1 ▸ List.mem_map_of_mem hv
      refine ⟨⟨fun x ↦ if hx : x = x₀ then ⟨p₁, hp₁B⟩
          else ⟨(hother x hx).choose.1, (hother x hx).choose.2.1⟩,
        fun x ↦ if hx : x = x₀ then L₁₀ else (hother x hx).choose_spec.choose, fun x ↦ by
          by_cases hx : x = x₀; · subst hx; simp [hL₁₀ne, hL₁₀nd, hL₁₀ch, hL₁₀hd, hL₁₀lt]
          · simp only [hx, ↓reduceDIte]
            let ⟨_, hne, hnd, hch, hhd, hlt⟩ := (hother x hx).choose_spec.choose_spec
            exact ⟨⟨hne, hnd, hch⟩, hhd, hlt⟩,
        fun x y hxy _ hwx hwy ↦ hdisj (fun h ↦ hxy (Subtype.ext (Sum.inl.inj (Subtype.mk.inj h))))
          (hmP₁ x hwx) (hmP₁ y hwy)⟩, hlink₂, Or.inr
        ⟨fun y ↦ if hy : y.1 = p₂ then ⟨t₂₀, ht₂₀⟩ else (hR (uSub hy)).choose,
          fun y ↦ if hy : y.1 = p₂ then L₂₀ else (hR (uSub hy)).choose_spec.choose, fun y ↦ by
            by_cases hy : y.1 = p₂ <;> simp only [hy, ↓reduceDIte]
            · exact ⟨⟨hL₂₀ne, hL₂₀nd, hL₂₀ch⟩, hy ▸ hL₂₀hd, hL₂₀lt⟩
            · exact (hR (uSub hy)).choose_spec.choose_spec.2,
          fun y₁ y₂ hy _ hw₁ hw₂ ↦ hdisj (fun h ↦ by
            by_cases h₁ : y₁.1 = p₂ <;> by_cases h₂ : y₂.1 = p₂ <;>
              simp only [h₁, h₂, ↓reduceDIte] at h
            exacts [hy (Subtype.ext (h₁.trans h₂.symm)), Sum.inl_ne_inr (Subtype.mk.inj h),
              Sum.inr_ne_inl (Subtype.mk.inj h), hy (Subtype.ext (Sum.inr.inj (Subtype.mk.inj h)))])
            (hmP₂ y₁ hw₁) (hmP₂ y₂ hw₂)⟩⟩
    · have hall (x : I₁) := hbot x fun t₂ ht₂ ht ↦ hcross ⟨x, t₂, ht₂, ht⟩
      have hlink₁_ins : IsLinkedInto D₁ (insert p₁ I₁) B₁ :=
        (isLinkedInto_insert_sink_iff hp₁B hp₁I hout).mpr
          ⟨fun x ↦ (hall x).choose, fun x ↦ (hall x).choose_spec.choose, fun x ↦
            let ⟨_, hne, hnd, hch, hhd, hlt⟩ := (hall x).choose_spec.choose_spec
            ⟨⟨hne, hnd, nodup_chain_avoid_sink hout (hall x).choose.2 hne hch hlt⟩, hhd, hlt⟩,
            fun x y hxy _ hwx hwy ↦
              hdisj (fun h ↦ hxy (Subtype.ext (Sum.inl.inj (Subtype.mk.inj h))))
                ((hall x).choose_spec.choose_spec.1 ▸ List.mem_map_of_mem hwx)
                ((hall y).choose_spec.choose_spec.1 ▸ List.mem_map_of_mem hwy)⟩
      exact ⟨hlink₁_ins.subset (subset_insert p₁ I₁), hlink₂, Or.inl hlink₁_ins⟩
  · rintro ⟨hlink₁, hlink₂, hlink₁_ins | hlink₂_ins⟩
    · exact (isLinkedInto_sumDigraph_of_parts (((isLinkedInto_insert_sink_iff hp₁B hp₁I hout).mp
          hlink₁_ins).mono_digraph (D₁ := ⟨fun u v ↦ D₁.Adj u v ∧ u ≠ p₁ ∧ v ≠ p₁⟩)
          (fun _ _ h ↦ h.1)) hlink₂).mono_digraph
        (D₁ := sumDigraph D₁ D₂) (D₂ := D) fun u v huv ↦ by
          cases u <;> cases v <;> first | exact huv | exact huv.elim
    · exact glueDigraph_link_of_inr_ins hp₂I hlink₁ hlink₂_ins

private noncomputable def isoOfPartitionedGround {α V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {M M₁ M₂ : Matroid α} {N₁ : Matroid V₁} {N₂ : Matroid V₂}
    (e₁ : M₁.Iso N₁) (e₂ : M₂.Iso N₂) {D : Digraph (V₁ ⊕ V₂)} {E'₁ : Set V₁} {E'₂ : Set V₂}
    {T' : Set (V₁ ⊕ V₂)} (hE₁ : E'₁ ⊆ N₁.E) (hE₂ : E'₂ ⊆ N₂.E)
    (hmemU : ∀ x ∈ M.E, x ∈ M₁.E ∪ M₂.E) (hdisj_on : ∀ x ∈ M.E, x ∈ M₁.E → x ∉ M₂.E)
    (hfwd₁ : ∀ (x : M₁.E), x.1 ∈ M.E ↔ (e₁.toEquiv x).1 ∈ E'₁)
    (hfwd₂ : ∀ (x : M₂.E), x.1 ∈ M.E ↔ (e₂.toEquiv x).1 ∈ E'₂)
    (hindep : ∀ I ⊆ M.E, M.Indep I ↔ (gammoid D (Sum.inl '' E'₁ ∪ Sum.inr '' E'₂) T').Indep
      (Sum.inl '' (e₁.image (I ∩ M₁.E)) ∪ Sum.inr '' (e₂.image (I ∩ M₂.E)))) :
    M.Iso (gammoid D (Sum.inl '' E'₁ ∪ Sum.inr '' E'₂) T') := by
  classical
  let fEmb : M.E → V₁ ⊕ V₂ := fun x ↦ if hx₁ : x.1 ∈ M₁.E
    then Sum.inl (e₁.toEquiv ⟨x.1, hx₁⟩).1
    else Sum.inr (e₂.toEquiv ⟨x.1, (hmemU x.1 x.2).resolve_left hx₁⟩).1
  have hf_inj : Injective fEmb := fun x y hxy ↦ by
    by_cases hx₁ : x.1 ∈ M₁.E <;> by_cases hy₁ : y.1 ∈ M₁.E <;>
      simp only [fEmb, hx₁, hy₁, ↓reduceDIte] at hxy
    exacts [Subtype.ext (Subtype.mk.inj (e₁.toEquiv.injective (Subtype.ext (Sum.inl.inj hxy)))),
      (Sum.inl_ne_inr hxy).elim, (Sum.inr_ne_inl hxy).elim,
      Subtype.ext (Subtype.mk.inj (e₂.toEquiv.injective (Subtype.ext (Sum.inr.inj hxy))))]
  have hrange : range fEmb = (gammoid D (Sum.inl '' E'₁ ∪ Sum.inr '' E'₂) T').E := by
    ext w; simp only [gammoid_ground, mem_range, mem_union, mem_image]; constructor
    · rintro ⟨x, rfl⟩; dsimp only [fEmb]; split_ifs with hx₁
      · exact Or.inl ⟨_, (hfwd₁ ⟨x.1, hx₁⟩).mp x.2, rfl⟩
      · exact Or.inr ⟨_, (hfwd₂ ⟨x.1, (hmemU x.1 x.2).resolve_left hx₁⟩).mp x.2, rfl⟩
    · rintro (⟨v₁, hv₁, rfl⟩ | ⟨v₂, hv₂, rfl⟩)
      · let x₁ := e₁.toEquiv.symm ⟨v₁, hE₁ hv₁⟩
        have heq₁ : (e₁.toEquiv x₁).1 = v₁ := congrArg Subtype.val (e₁.toEquiv.apply_symm_apply _)
        exact ⟨⟨x₁.1, (hfwd₁ x₁).mpr (heq₁.symm ▸ hv₁)⟩, by simp [fEmb, x₁.2, heq₁]⟩
      · let x₂ := e₂.toEquiv.symm ⟨v₂, hE₂ hv₂⟩
        have heq₂ : (e₂.toEquiv x₂).1 = v₂ := congrArg Subtype.val (e₂.toEquiv.apply_symm_apply _)
        have hxM : x₂.1 ∈ M.E := (hfwd₂ x₂).mpr (heq₂.symm ▸ hv₂)
        have hnb : x₂.1 ∉ M₁.E := fun h₁ ↦ hdisj_on _ hxM h₁ x₂.2
        exact ⟨⟨x₂.1, hxM⟩, by simp [fEmb, hnb, heq₂]⟩
  refine isoOfGroundEmbedding fEmb hf_inj hrange fun I hIE ↦ ?_
  have himg_eq : fEmb '' ((↑) ⁻¹' I) =
      Sum.inl '' (e₁.image (I ∩ M₁.E)) ∪ Sum.inr '' (e₂.image (I ∩ M₂.E)) := by
    ext w; constructor
    · rintro ⟨x, hxI, rfl⟩; dsimp only [fEmb]; split_ifs with hx₁
      · exact Or.inl ⟨_, ⟨e₁.toEquiv ⟨x.1, hx₁⟩, ⟨⟨x.1, hx₁⟩, ⟨hxI, hx₁⟩, rfl⟩, rfl⟩, rfl⟩
      · have hx₂ : x.1 ∈ M₂.E := (hmemU x.1 x.2).resolve_left hx₁
        exact Or.inr ⟨_, ⟨e₂.toEquiv ⟨x.1, hx₂⟩, ⟨⟨x.1, hx₂⟩, ⟨hxI, hx₂⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨_, ⟨⟨a, ha₁⟩, ⟨haI, _⟩, rfl⟩, rfl⟩, rfl⟩ |
              ⟨_, ⟨_, ⟨⟨b, hb₂⟩, ⟨hbI, _⟩, rfl⟩, rfl⟩, rfl⟩)
      · exact ⟨⟨a, hIE haI⟩, haI, by simp [fEmb, ha₁]⟩
      · have hnb : b ∉ M₁.E := fun h₁ ↦ hdisj_on _ (hIE hbI) h₁ hb₂
        exact ⟨⟨b, hIE hbI⟩, hbI, by simp [fEmb, hnb]⟩
  rw [himg_eq, hindep I hIE]

/-- The disjoint direct sum of two gammoids is a gammoid. -/
theorem IsGammoid.disjointSum {α : Type*} {M₁ M₂ : Matroid α} (hdisj : Disjoint M₁.E M₂.E)
    (h₁ : IsGammoid M₁) (h₂ : IsGammoid M₂) : IsGammoid (M₁.disjointSum M₂ hdisj) := by
  obtain ⟨V₁, _, D₁, E₁, T₁, ⟨e₁⟩⟩ := h₁; obtain ⟨V₂, _, D₂, E₂, T₂, ⟨e₂⟩⟩ := h₂
  let D : Digraph (V₁ ⊕ V₂) := sumDigraph D₁ D₂
  refine (Iso.isGammoid_iff (isoOfPartitionedGround e₁ e₂ (D := D) (E'₁ := E₁) (E'₂ := E₂)
    (T' := Sum.inl '' T₁ ∪ Sum.inr '' T₂) (by simp) (by simp)
    (fun _ hx ↦ disjointSum_ground_eq.subset hx) (fun _ _ hx₁ hx₂ ↦ hdisj.le_bot ⟨hx₁, hx₂⟩)
    (fun x ↦ ⟨fun _ ↦ (e₁.toEquiv x).2, fun _ ↦ disjointSum_ground_eq ▸ Or.inl x.2⟩)
    (fun x ↦ ⟨fun _ ↦ (e₂.toEquiv x).2, fun _ ↦ disjointSum_ground_eq ▸ Or.inr x.2⟩)
    fun I hIE ↦ ?_)).mpr (IsGammoid.of_gammoid D _ _)
  rw [disjointSum_ground_eq] at hIE
  have hsub₁ : e₁.image (I ∩ M₁.E) ⊆ E₁ := e₁.image_subset_ground _
  have hsub₂ : e₂.image (I ∩ M₂.E) ⊆ E₂ := e₂.image_subset_ground _
  rw [disjointSum_indep_iff, gammoid_indep_iff, and_iff_left hIE,
    and_iff_right (union_subset_union (image_mono hsub₁) (image_mono hsub₂)),
    ← e₁.indep_image_iff inter_subset_right, ← e₂.indep_image_iff inter_subset_right,
    gammoid_indep_iff, gammoid_indep_iff, and_iff_right hsub₁, and_iff_right hsub₂]
  exact ⟨fun ⟨h₁', h₂'⟩ ↦ isLinkedInto_sumDigraph_of_parts h₁' h₂', fun h ↦
    ⟨isLinkedInto_of_closed Sum.inl_injective
        (fun _ w hw ↦ by cases w with | inl v => exact ⟨v, rfl, hw⟩ | inr _ => exact hw.elim)
        (fun _ ↦ inl_mem_union_image.mpr) (fun _ ↦ inl_mem_union_image.mp) h,
      isLinkedInto_of_closed Sum.inr_injective
        (fun _ w hw ↦ by cases w with | inl _ => exact hw.elim | inr v => exact ⟨v, rfl, hw⟩)
        (fun _ ↦ inr_mem_union_image.mpr) (fun _ ↦ inr_mem_union_image.mp) h⟩⟩

/-- The 2-sum of two gammoids across a common nonloop basepoint `p` is a gammoid. -/
theorem IsGammoid.twoSum {α : Type*} {M₁ M₂ : Matroid α} {p : α}
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (h₁ : IsGammoid M₁) (h₂ : IsGammoid M₂) : IsGammoid (_root_.Matroid.twoSum M₁ M₂ p) := by
  have : M₁.Finite := IsGammoid.finite h₁; have : M₂.Finite := IsGammoid.finite h₂
  obtain ⟨V₁, _, D₁₀, E₁, T₁₀, ⟨e₁⟩⟩ := h₁; obtain ⟨V₂, _, D₂, E₂, T₂, ⟨e₂⟩⟩ := h₂
  let p₁ : V₁ := (e₁.toEquiv ⟨p, hp₁.mem_ground⟩).1
  let p₂ : V₂ := (e₂.toEquiv ⟨p, hp₂.mem_ground⟩).1
  have himg_p₁ : e₁.image {p} = {p₁} := iso_image_singleton e₁ hp₁.mem_ground
  have himg_p₂ : e₂.image {p} = {p₂} := iso_image_singleton e₂ hp₂.mem_ground
  have hp₁_ind : (gammoid D₁₀ E₁ T₁₀).Indep {p₁} := himg_p₁ ▸
    (e₁.indep_image_iff (singleton_subset_iff.mpr hp₁.mem_ground)).mpr (indep_singleton.mpr hp₁)
  obtain ⟨B₁, hB₁, hp₁B₁⟩ :=
    (strictGammoid_indep_iff.mpr (gammoid_indep_iff.mp hp₁_ind).2).exists_isBase_superset
  obtain ⟨D₁, hout₁, hSG₁⟩ := exists_digraph_strictGammoid_eq_of_isBase hB₁
  have hfwd {W : Type} {N : Matroid α} {G : Matroid W} (e : N.Iso G) (hpN : p ∈ N.E)
      (hsub : N.E ⊆ M₁.E ∪ M₂.E) (x : N.E) :
      x.1 ∈ (_root_.Matroid.twoSum M₁ M₂ p).E ↔
        (e.toEquiv x).1 ∈ G.E \ {(e.toEquiv ⟨p, hpN⟩).1} := by
    rw [twoSum_ground, mem_sdiff, mem_sdiff, mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, hne⟩ ↦ ⟨(e.toEquiv x).2,
        fun hEq ↦ hne (congrArg Subtype.val (e.toEquiv.injective (Subtype.ext hEq)))⟩,
      fun ⟨_, hne⟩ ↦ ⟨hsub x.2, fun hEq ↦
        hne (congrArg (fun z ↦ (e.toEquiv z).1) (Subtype.ext hEq : x = ⟨p, hpN⟩))⟩⟩
  refine (Iso.isGammoid_iff (isoOfPartitionedGround e₁ e₂ (D := glueDigraph D₁ D₂ p₁ p₂)
    (E'₁ := E₁ \ {p₁}) (E'₂ := E₂ \ {p₂})
    (T' := Sum.inl '' (B₁ \ {p₁}) ∪ Sum.inr '' T₂) (by simp) (by simp)
    (fun _ hx ↦ ((twoSum_ground M₁ M₂ p).subset hx).1)
    (fun _ hx hx₁ hx₂ ↦ ((twoSum_ground M₁ M₂ p).subset hx).2 (hinter ▸ ⟨hx₁, hx₂⟩))
    (fun x ↦ by simpa [p₁] using hfwd e₁ hp₁.mem_ground subset_union_left x)
    (fun x ↦ by simpa [p₂] using hfwd e₂ hp₂.mem_ground subset_union_right x)
    fun I hIE ↦ ?_)).mpr (IsGammoid.of_gammoid (glueDigraph D₁ D₂ p₁ p₂) _ _)
  rw [twoSum_ground] at hIE; have hpI : p ∉ I := fun hp ↦ (hIE hp).2 rfl
  have hp_not_img {W : Type} {N : Matroid α} {G : Matroid W} (e : N.Iso G) (hpN : p ∈ N.E) :
      (e.toEquiv ⟨p, hpN⟩).1 ∉ e.image (I ∩ N.E) := by
    rintro ⟨_, ⟨⟨a, _⟩, ⟨haI, _⟩, hEq⟩, hval⟩
    exact (Subtype.mk.inj (e.toEquiv.injective (hEq.trans (Subtype.ext hval))) ▸ hpI : _) haI
  have hsubE' : Sum.inl '' (e₁.image (I ∩ M₁.E)) ∪ Sum.inr '' (e₂.image (I ∩ M₂.E)) ⊆
      Sum.inl '' (E₁ \ {p₁}) ∪ Sum.inr '' (E₂ \ {p₂}) := union_subset_union
    (image_mono fun _ hv ↦ ⟨e₁.image_subset_ground _ hv,
      fun h ↦ by subst h; exact hp_not_img e₁ hp₁.mem_ground hv⟩)
    (image_mono fun _ hv ↦ ⟨e₂.image_subset_ground _ hv,
      fun h ↦ by subst h; exact hp_not_img e₂ hp₂.mem_ground hv⟩)
  have hlink_iff₁ {X : Set α} (hX : X ⊆ M₁.E) :
      IsLinkedInto D₁ (e₁.image X) B₁ ↔ M₁.Indep X := by
    have hsub₁ : e₁.image X ⊆ E₁ := e₁.image_subset_ground X
    rw [← strictGammoid_indep_iff, ← hSG₁, ← e₁.indep_image_iff hX, gammoid_indep_iff,
      strictGammoid_indep_iff, and_iff_right hsub₁]
  have hlink_iff₂ {X : Set α} (hX : X ⊆ M₂.E) :
      IsLinkedInto D₂ (e₂.image X) T₂ ↔ M₂.Indep X := by
    have hsub₂ : e₂.image X ⊆ E₂ := e₂.image_subset_ground X
    rw [← e₂.indep_image_iff hX, gammoid_indep_iff, and_iff_right hsub₂]
  rw [twoSum_def, delete_indep_iff, parallelConn_indep_iff hinter (.inl hp₁),
    parallelConnIndep_def, disjoint_singleton_right, and_iff_left hpI,
    and_iff_right (hIE.trans sdiff_subset), gammoid_indep_iff, and_iff_right hsubE',
    isLinkedInto_glueDigraph_iff (hp₁B₁ rfl) (hout₁ p₁ (hp₁B₁ rfl))
      (hp_not_img e₁ hp₁.mem_ground) (hp_not_img e₂ hp₂.mem_ground),
    ← show e₁.image (insert p (I ∩ M₁.E)) = insert p₁ (e₁.image (I ∩ M₁.E)) by
      rw [← singleton_union, e₁.image_union, himg_p₁, singleton_union],
    ← show e₂.image (insert p (I ∩ M₂.E)) = insert p₂ (e₂.image (I ∩ M₂.E)) by
      rw [← singleton_union, e₂.image_union, himg_p₂, singleton_union],
    hlink_iff₁ inter_subset_right, hlink_iff₂ inter_subset_right,
    hlink_iff₁ (insert_subset hp₁.mem_ground inter_subset_right),
    hlink_iff₂ (insert_subset hp₂.mem_ground inter_subset_right)]

/-- Non-vacuity witness: on `Fin 5`, two uniform 3-element gammoids `U_{2,3}` meeting in a
common nonloop basepoint `2` have a 4-element gammoid 2-sum containing both a 3-element independent
set and a dependent 4-element ground subset. -/
theorem exists_isGammoid_twoSum_nontrivial :
    ∃ (M₁ M₂ : Matroid (Fin 5)) (p : Fin 5),
      M₁.E ∩ M₂.E = {p} ∧ M₁.IsNonloop p ∧ M₂.IsNonloop p ∧
      IsGammoid M₁ ∧ IsGammoid M₂ ∧ IsGammoid (twoSum M₁ M₂ p) ∧
      (twoSum M₁ M₂ p).Indep {0, 3, 4} ∧
      ¬ (twoSum M₁ M₂ p).Indep {0, 1, 3, 4} := by
  let M₁ : Matroid (Fin 5) := unifOn {0, 1, 2} 2; let M₂ : Matroid (Fin 5) := unifOn {2, 3, 4} 2
  have _ : M₁.Finite := ⟨Set.toFinite _⟩; have _ : M₂.Finite := ⟨Set.toFinite _⟩
  have hcard (a b c : Fin 5) : ({a, b, c} : Set (Fin 5)).ncard ≤ 3 :=
    (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans (by simp)))
  have hinter : M₁.E ∩ M₂.E = {2} := ext fun x ↦ by fin_cases x <;> simp [M₁, M₂]
  have hp₁ : M₁.IsNonloop 2 := indep_singleton.mp (unifOn_indep_iff.mpr ⟨by simp, by simp⟩)
  have hp₂ : M₂.IsNonloop 2 := indep_singleton.mp (unifOn_indep_iff.mpr ⟨by simp, by simp⟩)
  have hg₁ := isGammoid_of_ncard_le_three (M := M₁) (hcard 0 1 2)
  have hg₂ := isGammoid_of_ncard_le_three (M := M₂) (hcard 2 3 4)
  refine ⟨M₁, M₂, 2, hinter, hp₁, hp₂, hg₁, hg₂, IsGammoid.twoSum hinter hp₁ hp₂ hg₁ hg₂, ?_, ?_⟩
  · have hi1 : ({0, 3, 4} : Set (Fin 5)) ∩ M₁.E = {0} := ext fun x ↦ by fin_cases x <;> simp [M₁]
    have hi2 : ({0, 3, 4} : Set (Fin 5)) ∩ M₂.E = {3, 4} := ext fun x ↦ by fin_cases x <;> simp [M₂]
    rw [twoSum_def, delete_indep_iff, parallelConn_indep_iff hinter (.inl hp₁),
      parallelConnIndep_def, disjoint_singleton_right]
    refine ⟨⟨fun _ hx ↦ by rcases hx with rfl | rfl | rfl <;> simp [M₁, M₂],
      by rw [hi1, unifOn_indep_iff]; simp,
      by rw [hi2, unifOn_indep_iff, encard_pair (by decide)]; simp,
      Or.inl (by rw [hi1, unifOn_indep_iff, encard_pair (by decide)]
                 exact ⟨fun _ hx ↦ by rcases hx with rfl | rfl <;> simp, by simp⟩)⟩, by decide⟩
  · rw [twoSum_def, delete_indep_iff, parallelConn_indep_iff hinter (.inl hp₁),
      parallelConnIndep_def]
    rintro ⟨⟨_, _, _, h1p | h2p⟩, _⟩
    · rw [show ({0, 1, 3, 4} : Set (Fin 5)) ∩ M₁.E = {0, 1} from
          ext fun x ↦ by fin_cases x <;> simp [M₁],
        unifOn_indep_iff, encard_insert_of_notMem (by decide), encard_pair (by decide)] at h1p
      exact absurd h1p.2 (by decide)
    · rw [show ({0, 1, 3, 4} : Set (Fin 5)) ∩ M₂.E = {3, 4} from
          ext fun x ↦ by fin_cases x <;> simp [M₂],
        unifOn_indep_iff, encard_insert_of_notMem (by decide), encard_pair (by decide)] at h2p
      exact absurd h2p.2 (by decide)

end SumsAndConnections

end PaperLib.Matroid
