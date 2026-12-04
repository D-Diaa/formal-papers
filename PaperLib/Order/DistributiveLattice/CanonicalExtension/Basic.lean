module

public import PaperLib.Order.DistributiveLattice.CanonicalExtension.Defs
public import PaperLib.Order.CompleteLattice.CompleteIrreducible

import Mathlib.Order.Zorn

/-!
# Canonical Extensions: Irreducible Density, `kappaIso`, and Uniqueness

This module proves the structural properties of any canonical extension `e : A → C`:
irreducible density (`CompleteInfIrred` and `CompleteSupIrred`), the prime-filter correspondence
`PaperLib.Order.DistributiveLattice.CanonicalExtension.primeFilterInf`/
`PaperLib.Order.DistributiveLattice.CanonicalExtension.primeFilterSup`, complete primality,
the canonical order isomorphism `PaperLib.Order.DistributiveLattice.CanonicalExtension.kappaIso e :`
`{j : C // CompleteSupIrred j} ≃o {m : C // CompleteInfIrred m}`, and uniqueness of canonical
extensions up to unique `OrderIso` fixing `A`.

## Main declarations

In `PaperLib.Order.DistributiveLattice.CanonicalExtension`:
- `IsCanonicalExtension.mem_openElems_of_completeInfIrred`,
  `IsCanonicalExtension.mem_closedElems_of_completeSupIrred`.
- `IsCanonicalExtension.isInfDense_completeInfIrred`,
  `IsCanonicalExtension.isSupDense_completeSupIrred`.
- `IsCanonicalExtension.sInf_le_iff_of_completeInfIrred`,
  `IsCanonicalExtension.le_sSup_iff_of_completeSupIrred`,
  `IsCanonicalExtension.inf_le_iff_of_completeInfIrred`,
  `IsCanonicalExtension.le_sup_iff_of_completeSupIrred`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.kappa`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.kappaInv`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.kappaIso`,
  `IsCanonicalExtension.le_kappaIso_iff`, `IsCanonicalExtension.kappaIso_symm_le_iff`.
- `IsCanonicalExtension.uniqueOrderIso`, `IsCanonicalExtension.existsUnique_orderIso_fixing`.
-/

public section

open Function OrderDual Set

/-! ### General properties of any canonical extension -/

namespace PaperLib.Order.DistributiveLattice

namespace CanonicalExtension

section GeneralTheory

variable {A C : Type*} [DistribLattice A] [BoundedOrder A] [CompleteLattice C]

/-- Every completely meet-irreducible element of `C` is open. -/
theorem IsCanonicalExtension.mem_openElems_of_completeInfIrred {e : BoundedLatticeHom A C}
    [he : IsCanonicalExtension e] {m : C} (hm : CompleteInfIrred m) : m ∈ OpenElems e := by
  obtain ⟨S, hS, hms⟩ := he.isDense.2 m; exact hS (hm S hms)

/-- Every completely join-irreducible element of `C` is closed. -/
theorem IsCanonicalExtension.mem_closedElems_of_completeSupIrred {e : BoundedLatticeHom A C}
    [he : IsCanonicalExtension e] {j : C} (hj : CompleteSupIrred j) : j ∈ ClosedElems e := by
  obtain ⟨S, hS, hjs⟩ := he.isDense.1 j; exact hS (hj S hjs)

private theorem exists_completeInfIrred_separation_zorn (e : BoundedLatticeHom A C)
    [he : IsCanonicalExtension e] {u v : C} (hvu : ¬ v ≤ u) :
    ∃ m : C, CompleteInfIrred m ∧ u ≤ m ∧ ¬ v ≤ m := by
  obtain ⟨Su, hSu, rfl⟩ := he.isDense.2 u
  obtain ⟨o, hoSu, hvo⟩ : ∃ o ∈ Su, ¬ v ≤ o := by by_contra h; push Not at h; exact hvu (le_sInf h)
  obtain ⟨Sv, hSv, hv⟩ := he.isDense.1 v
  obtain ⟨k, hkSv, hko⟩ : ∃ k ∈ Sv, ¬ k ≤ o := by
    by_contra h; push Not at h; exact hvo (hv ▸ sSup_le h)
  let 𝒮 : Set C := {w : C | w ∈ OpenElems e ∧ o ≤ w ∧ ¬ k ≤ w}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒮, ∀ z ∈ c, z ≤ ub := by
    intro c hc𝒮 hc_chain w₀ hw₀
    refine ⟨sSup c, ⟨sSup_mem_openElems e fun w hw ↦ (hc𝒮 hw).1,
      (hc𝒮 hw₀).2.1.trans (le_sSup hw₀), fun hksup ↦ ?_⟩, fun w hw ↦ le_sSup hw⟩
    obtain ⟨T, hT⟩ := hSv hkSv
    let I : Set A := ⋃ w ∈ c, {a : A | e a ≤ w}
    have hsup_eq : sSup c = sSup (e '' I) := le_antisymm
      (sSup_le fun w hw ↦ (openElems_eq_sSup e (hc𝒮 hw).1) ▸
        sSup_le_sSup (Set.image_mono (Set.subset_biUnion_of_mem (u := fun w ↦ {a | e a ≤ w}) hw)))
      (sSup_le fun _ ⟨a, ha, hae⟩ ↦ by
        simp only [I, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at ha
        obtain ⟨w, hwc, haw⟩ := ha; exact hae ▸ haw.trans (le_sSup hwc))
    obtain ⟨T', S', hT', hS', hT'S'⟩ := he.isCompact T I (by rw [← hT, ← hsup_eq]; exact hksup)
    have hmax : ∀ T : Finset A, (∀ a ∈ T, ∃ w ∈ c, e a ≤ w) → ∃ w ∈ c, ∀ a ∈ T, e a ≤ w := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; exact ⟨w₀, hw₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | cons a s has ih =>
        intro hT
        obtain ⟨w₁, hw₁, hs⟩ := ih fun x hx ↦ hT x (Finset.mem_cons_of_mem hx)
        obtain ⟨w₂, hw₂, ha⟩ := hT a (Finset.mem_cons_self a s)
        rcases hc_chain.total hw₁ hw₂ with h₁₂ | h₂₁
        · exact ⟨w₂, hw₂, fun x hx ↦ (Finset.mem_cons.mp hx).elim (· ▸ ha)
            fun hxs ↦ (hs x hxs).trans h₁₂⟩
        · exact ⟨w₁, hw₁, fun x hx ↦ (Finset.mem_cons.mp hx).elim (· ▸ ha.trans h₂₁) (hs x)⟩
    obtain ⟨w, hwc, hw_bound⟩ := hmax S' fun a ha ↦ by simpa [I] using hS' ha
    exact (hc𝒮 hwc).2.2 <| (hT ▸ le_iInf₂ fun a ha ↦
      sInf_le (Set.mem_image_of_mem e (hT' ha))).trans_eq (Finset.inf_eq_iInf _ _).symm |>.trans
      hT'S' |>.trans (Finset.sup_le hw_bound)
  obtain ⟨m, hom, hm⟩ := zorn_le_nonempty₀ 𝒮 hchain o ⟨hSu hoSu, le_rfl, hko⟩
  refine ⟨m, fun D hmD ↦ ?_, (sInf_le hoSu).trans hom,
    fun hvm ↦ hm.prop.2.2 ((hv ▸ le_sSup hkSv).trans hvm)⟩
  by_contra hm_not
  have hlt : ∀ d ∈ D, m < d := fun d hd ↦
    lt_of_le_of_ne (hmD ▸ sInf_le hd) fun hdm ↦ hm_not (hdm ▸ hd)
  refine hm.prop.2.2 (hmD ▸ le_sInf fun d hd ↦ ?_)
  rw [he.dense_open_eq_sInf e d]
  refine le_sInf fun o' ⟨ho', hdo'⟩ ↦ ?_
  have hmo' : m < o' := (hlt d hd).trans_le hdo'
  by_contra hko'_not
  exact hmo'.ne (hm.eq_of_le ⟨ho', hm.prop.2.1.trans hmo'.le, hko'_not⟩ hmo'.le)

/-- Completely meet-irreducible elements are meet-dense in any canonical extension. -/
theorem IsCanonicalExtension.isInfDense_completeInfIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] : IsInfDense {m : C | CompleteInfIrred m} := by
  rw [isInfDense_iff_eq_sInf]; intro u
  refine le_antisymm (le_sInf fun _ hm ↦ hm.2) ?_
  by_contra hnot
  obtain ⟨m, hm, hum, hnotle⟩ := exists_completeInfIrred_separation_zorn e hnot
  exact hnotle (sInf_le ⟨hm, hum⟩)

/-- Completely join-irreducible elements are join-dense in any canonical extension. -/
theorem IsCanonicalExtension.isSupDense_completeSupIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] : IsSupDense {j : C | CompleteSupIrred j} := by
  rw [← isInfDense_toDual]
  convert IsCanonicalExtension.isInfDense_completeInfIrred (BoundedLatticeHom.dual e) using 1
  ext x; simp

/-! #### Prime filter correspondence, complete primality, and `kappaIso` -/

/-- Closed meet in `C` generated by the image of a filter `P` on `A`. -/
@[expose]
def primeFilterInf (e : BoundedLatticeHom A C) (P : Order.PFilter A) : C :=
  sInf (e '' (P : Set A))

/-- Open join in `C` generated by the complement of a filter `P` on `A`. -/
@[expose]
def primeFilterSup (e : BoundedLatticeHom A C) (P : Order.PFilter A) : C :=
  sSup (e '' (P : Set A)ᶜ)

lemma not_primeFilterInf_le_primeFilterSup (e : BoundedLatticeHom A C)
    [he : IsCanonicalExtension e] (P : Order.PFilter A) (hP : P.IsPrime) :
    ¬ primeFilterInf e P ≤ primeFilterSup e P := by
  intro hle
  obtain ⟨S', T', hS', hT', hST⟩ := he.isCompact (P : Set A) (P : Set A)ᶜ hle
  have h1 : S'.inf e = e (S'.inf id) := (map_finset_inf e S' id).symm
  have h2 : T'.sup e = e (T'.sup id) := (map_finset_sup e T' id).symm
  rw [h1, h2, IsCanonicalExtension.le_iff_le] at hST
  have hS'_mem : S'.inf id ∈ P :=
    Finset.inf_induction Order.PFilter.top_mem (fun _ ha _ hb ↦ P.inf_mem ha hb) fun a ha ↦ hS' ha
  have hT'_not : T'.sup id ∉ P := by
    let pair := hP.toPrimePair
    refine Finset.sup_induction (fun h ↦ ?_) (fun a ha b hb hab ↦ ?_) fun a ha ↦ hT' ha
    · have hI : (⊥ : A) ∈ pair.I := Order.Ideal.bot_mem pair.I
      rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at hI; exact hI h
    · have haI : a ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact ha
      have hbI : b ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hb
      have habI : a ⊔ b ∈ pair.I := Order.Ideal.sup_mem haI hbI
      rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at habI; exact habI hab
  exact hT'_not (P.mem_of_le hST hS'_mem)

lemma primeFilterInf_le_iff_not_le_primeFilterSup (e : BoundedLatticeHom A C)
    [he : IsCanonicalExtension e] (P : Order.PFilter A) (hP : P.IsPrime) {u : C} :
    primeFilterInf e P ≤ u ↔ ¬ u ≤ primeFilterSup e P := by
  refine ⟨fun hju hum ↦ not_primeFilterInf_le_primeFilterSup e P hP (hju.trans hum), fun hum ↦ ?_⟩
  obtain ⟨S, hS, rfl⟩ := he.isDense.1 u
  obtain ⟨k, hkS, hkm⟩ : ∃ k ∈ S, ¬ k ≤ primeFilterSup e P := by
    by_contra h; push Not at h; exact hum (sSup_le h)
  refine le_trans ?_ (le_sSup hkS)
  rw [closedElems_eq_sInf e (hS hkS)]
  refine le_sInf ?_; rintro _ ⟨a, ha, rfl⟩
  by_cases haP : a ∈ P
  · exact sInf_le (Set.mem_image_of_mem e haP)
  · exact (hkm (ha.trans (le_sSup (Set.mem_image_of_mem e haP)))).elim

lemma completeInfIrred_primeFilterSup (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] (P : Order.PFilter A) (hP : P.IsPrime) :
    CompleteInfIrred (primeFilterSup e P) := fun S hS ↦ by
  by_contra hnot
  exact not_primeFilterInf_le_primeFilterSup e P hP
    ((le_sInf fun x hx ↦ (primeFilterInf_le_iff_not_le_primeFilterSup e P hP).mpr
      fun hle ↦ hnot (le_antisymm (hS ▸ sInf_le hx) hle ▸ hx)).trans_eq hS.symm)

lemma completeSupIrred_primeFilterInf (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] (P : Order.PFilter A) (hP : P.IsPrime) :
    CompleteSupIrred (primeFilterInf e P) := fun S hS ↦ by
  by_contra hnot
  have hsup : sSup S ≤ primeFilterSup e P := sSup_le fun x hx ↦ by_contra fun hxm ↦
    hnot (le_antisymm ((primeFilterInf_le_iff_not_le_primeFilterSup e P hP).mpr hxm)
      (hS ▸ le_sSup hx) ▸ hx)
  exact not_primeFilterInf_le_primeFilterSup e P hP (hS.le.trans hsup)

lemma primeFilterInf_le_embed_iff (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] (P : Order.PFilter A) (hP : P.IsPrime) (a : A) :
    primeFilterInf e P ≤ e a ↔ a ∈ P :=
  ⟨fun hle ↦ by_contra fun haP ↦ not_primeFilterInf_le_primeFilterSup e P hP
    (hle.trans (le_sSup (Set.mem_image_of_mem e haP))),
   fun haP ↦ sInf_le (Set.mem_image_of_mem e haP)⟩

lemma exists_primeFilter_of_completeInfIrred (e : BoundedLatticeHom A C)
    [he : IsCanonicalExtension e] {m : C} (hm : CompleteInfIrred m) :
    ∃ P : Order.PFilter A, P.IsPrime ∧ m = primeFilterSup e P := by
  have hI_open : m ∈ OpenElems e := he.mem_openElems_of_completeInfIrred hm
  have hprime_dense : m = sInf {primeFilterSup e P | (P : Order.PFilter A) (_ : P.IsPrime)
      (_ : m ≤ primeFilterSup e P)} := by
    refine le_antisymm (le_sInf (by rintro _ ⟨P, _hP, hle, rfl⟩; exact hle)) ?_
    by_contra hnot
    set w := sInf {primeFilterSup e P | (P : Order.PFilter A) (_ : P.IsPrime)
      (_ : m ≤ primeFilterSup e P)}
    obtain ⟨k, hk_closed, hkw, hkm⟩ : ∃ k ∈ ClosedElems e, k ≤ w ∧ ¬ k ≤ m := by
      obtain ⟨S, hS, hw⟩ := he.isDense.1 w
      by_contra h; push Not at h
      exact hnot (hw ▸ sSup_le fun k hk ↦ h k (hS hk) (hw ▸ le_sSup hk))
    let Filt : Order.PFilter A := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
      (F := {a : A | k ≤ e a}) ⟨⊤, by simp⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, by change k ≤ e (a ⊓ b); rw [map_inf]; exact le_inf ha hb,
        inf_le_left, inf_le_right⟩)
      (fun {a b} hab ha ↦ ha.trans (OrderHomClass.mono e hab))
    let Idl : Order.Ideal A :=
      { carrier := {a : A | e a ≤ m}
        lower' := fun {a b} hab hb ↦ (OrderHomClass.mono e hab).trans hb
        nonempty' := ⟨⊥, by simp⟩
        directed' := fun a ha b hb ↦ ⟨a ⊔ b, by
          change e (a ⊔ b) ≤ m; rw [map_sup]; exact sup_le ha hb, le_sup_left, le_sup_right⟩ }
    have hdisj : Disjoint (Filt : Set A) (Idl : Set A) := by
      rw [Set.disjoint_left]; intro a haF haI; exact hkm (haF.trans haI)
    obtain ⟨P, hP, hFP, hPI⟩ := primeFilter_of_disjoint_filter_ideal hdisj
    have hm_le : m ≤ primeFilterSup e P := by
      rw [openElems_eq_sSup e hI_open]
      exact sSup_le fun _ ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸
        le_sSup (Set.mem_image_of_mem e fun haP ↦ Set.disjoint_left.mp hPI haP ha)
    have hj_le_k : primeFilterInf e P ≤ k := by
      rw [closedElems_eq_sInf e hk_closed]
      exact le_sInf fun _ ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ sInf_le (Set.mem_image_of_mem e (hFP ha))
    exact not_primeFilterInf_le_primeFilterSup e P hP
      (hj_le_k.trans (hkw.trans (sInf_le ⟨P, hP, hm_le, rfl⟩)))
  obtain ⟨P, hP, _, hEq⟩ := hm _ hprime_dense
  exact ⟨P, hP, hEq.symm⟩

lemma exists_primeFilter_of_completeSupIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {j : C} (hj : CompleteSupIrred j) :
    ∃ P : Order.PFilter A, P.IsPrime ∧ j = primeFilterInf e P := by
  obtain ⟨P, hP, hEq⟩ := exists_primeFilter_of_completeInfIrred (BoundedLatticeHom.dual e)
    (completeInfIrred_toDual.mpr hj)
  have hQ_ideal : Order.IsIdeal {a : A | toDual a ∈ P} :=
    ⟨fun {a b} hab ha ↦ P.mem_of_le (OrderDual.toDual_le_toDual.mpr hab) ha,
      ⟨⊥, by change (⊤ : Aᵒᵈ) ∈ P; exact Order.PFilter.top_mem⟩,
      fun a ha b hb ↦ ⟨a ⊔ b, P.inf_mem ha hb, le_sup_left, le_sup_right⟩⟩
  let Q : Order.PFilter A := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {a : A | toDual a ∉ P})
    ⟨⊤, fun htop ↦ by
      let pair := hP.toPrimePair
      obtain ⟨x, hx⟩ := pair.I.nonempty
      rw [← pair.compl_F_eq_I] at hx
      exact hx (P.mem_of_le bot_le htop)⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, fun hab ↦ (pfilter_sup_mem_iff_aux P hP hab).elim ha hb,
      inf_le_left, inf_le_right⟩)
    (fun {a b} hab ha hb ↦ ha (P.mem_of_le (OrderDual.toDual_le_toDual.mpr hab) hb))
  have hQ : Q.IsPrime := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun {a b} hab ha ↦ not_not.mpr (hQ_ideal.IsLowerSet hab (not_not.mp ha)), ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hQ_ideal.Nonempty; exact ⟨x, not_not.mpr hx⟩
    · intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := hQ_ideal.Directed a (not_not.mp ha) b (not_not.mp hb)
      exact ⟨c, not_not.mpr hc, hac, hbc⟩
  refine ⟨Q, hQ, ?_⟩
  have h1 := congrArg ofDual hEq
  rw [ofDual_toDual] at h1
  change j = ofDual (sSup (BoundedLatticeHom.dual e '' (P : Set Aᵒᵈ)ᶜ)) at h1
  rw [ofDual_sSup] at h1
  rw [h1]
  refine congrArg sInf (Set.ext fun c ↦ ?_)
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, OrderDual.exists]
  rfl
where
  pfilter_sup_mem_iff_aux (P : Order.PFilter Aᵒᵈ) (hP : P.IsPrime) {x y : Aᵒᵈ} :
      x ⊔ y ∈ P → x ∈ P ∨ y ∈ P := by
    intro hxy
    by_contra hcon; push Not at hcon
    let pair := hP.toPrimePair
    have hxI : x ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.1
    have hyI : y ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.2
    have hxyI : x ⊔ y ∈ pair.I := Order.Ideal.sup_mem hxI hyI
    rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at hxyI; exact hxyI hxy

/-- Every completely meet-irreducible element in a canonical extension is completely meet-prime. -/
theorem IsCanonicalExtension.sInf_le_iff_of_completeInfIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {m : C} (hm : CompleteInfIrred m) {S : Set C} :
    sInf S ≤ m ↔ ∃ x ∈ S, x ≤ m := by
  refine ⟨fun hle ↦ ?_, fun ⟨x, hx, hxm⟩ ↦ (sInf_le hx).trans hxm⟩
  obtain ⟨P, hP, rfl⟩ := exists_primeFilter_of_completeInfIrred e hm
  by_contra hnot; push Not at hnot
  have hinf : primeFilterInf e P ≤ sInf S := le_sInf fun x hx ↦
    (primeFilterInf_le_iff_not_le_primeFilterSup e P hP).mpr (hnot x hx)
  exact not_primeFilterInf_le_primeFilterSup e P hP (hinf.trans hle)

/-- Every completely join-irreducible element in a canonical extension is completely join-prime. -/
theorem IsCanonicalExtension.le_sSup_iff_of_completeSupIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {j : C} (hj : CompleteSupIrred j) {S : Set C} :
    j ≤ sSup S ↔ ∃ x ∈ S, j ≤ x := by
  rw [← toDual_le_toDual, toDual_sSup]
  have hj' : CompleteInfIrred (toDual j) := completeInfIrred_toDual.mpr hj
  exact (IsCanonicalExtension.sInf_le_iff_of_completeInfIrred (BoundedLatticeHom.dual e) hj').trans
    (by simp)

theorem IsCanonicalExtension.inf_le_iff_of_completeInfIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {m : C} (hm : CompleteInfIrred m) {x y : C} :
    x ⊓ y ≤ m ↔ x ≤ m ∨ y ≤ m := by
  simpa [sInf_pair] using IsCanonicalExtension.sInf_le_iff_of_completeInfIrred e hm (S := {x, y})

theorem IsCanonicalExtension.le_sup_iff_of_completeSupIrred (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {j : C} (hj : CompleteSupIrred j) {x y : C} :
    j ≤ x ⊔ y ↔ j ≤ x ∨ j ≤ y := by
  simpa [sSup_pair] using IsCanonicalExtension.le_sSup_iff_of_completeSupIrred e hj (S := {x, y})

/-- The canonical map `κ : J(C) → M(C)` defined by `j ↦ sSup {e a | ¬ j ≤ e a}`. -/
@[expose]
def kappa (e : BoundedLatticeHom A C) (j : C) : C := sSup {e a | (a : A) (_ : ¬ j ≤ e a)}

lemma kappa_def (e : BoundedLatticeHom A C) (j : C) :
    kappa e j = sSup {e a | (a : A) (_ : ¬ j ≤ e a)} := rfl

/-- The inverse map `κ⁻¹ : M(C) → J(C)` defined by `m ↦ sInf {e a | ¬ e a ≤ m}`. -/
@[expose]
def kappaInv (e : BoundedLatticeHom A C) (m : C) : C := sInf {e a | (a : A) (_ : ¬ e a ≤ m)}

lemma kappaInv_def (e : BoundedLatticeHom A C) (m : C) :
    kappaInv e m = sInf {e a | (a : A) (_ : ¬ e a ≤ m)} := rfl

private lemma kappa_primeFilterInf (e : BoundedLatticeHom A C) [IsCanonicalExtension e]
    (P : Order.PFilter A) (hP : P.IsPrime) :
    kappa e (primeFilterInf e P) = primeFilterSup e P := by
  refine congrArg sSup (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, fun haP ↦ ha (sInf_le (Set.mem_image_of_mem e haP)), h⟩,
    fun ⟨a, haP, h⟩ ↦ ⟨a, fun hle ↦ not_primeFilterInf_le_primeFilterSup e P hP
      (hle.trans (le_sSup (Set.mem_image_of_mem e haP))), h⟩⟩

private lemma kappaInv_primeFilterSup (e : BoundedLatticeHom A C) [IsCanonicalExtension e]
    (P : Order.PFilter A) (hP : P.IsPrime) :
    kappaInv e (primeFilterSup e P) = primeFilterInf e P := by
  refine congrArg sInf (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, by_contra fun haP ↦ ha (le_sSup (Set.mem_image_of_mem e haP)), h⟩,
    fun ⟨a, haP, h⟩ ↦ ⟨a, fun hle ↦ not_primeFilterInf_le_primeFilterSup e P hP
      ((sInf_le (Set.mem_image_of_mem e haP)).trans hle), h⟩⟩

/-- `kappa e j` is completely meet-irreducible whenever `j` is completely join-irreducible. -/
theorem IsCanonicalExtension.completeInfIrred_kappa (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {j : C} (hj : CompleteSupIrred j) : CompleteInfIrred (kappa e j) := by
  obtain ⟨P, hP, rfl⟩ := exists_primeFilter_of_completeSupIrred e hj
  rw [kappa_primeFilterInf e P hP]; exact completeInfIrred_primeFilterSup e P hP

/-- `kappaInv e m` is completely join-irreducible whenever `m` is completely meet-irreducible. -/
theorem IsCanonicalExtension.completeSupIrred_kappaInv (e : BoundedLatticeHom A C)
    [IsCanonicalExtension e] {m : C} (hm : CompleteInfIrred m) :
    CompleteSupIrred (kappaInv e m) := by
  obtain ⟨P, hP, rfl⟩ := exists_primeFilter_of_completeInfIrred e hm
  rw [kappaInv_primeFilterSup e P hP]; exact completeSupIrred_primeFilterInf e P hP

/-- Canonical order isomorphism `κ : J(C) ≃o M(C)` for any canonical extension `e : A → C`. -/
@[expose]
noncomputable def kappaIso (e : BoundedLatticeHom A C) [IsCanonicalExtension e] :
    {j : C // CompleteSupIrred j} ≃o {m : C // CompleteInfIrred m} where
  toFun j := ⟨kappa e j.1, IsCanonicalExtension.completeInfIrred_kappa e j.2⟩
  invFun m := ⟨kappaInv e m.1, IsCanonicalExtension.completeSupIrred_kappaInv e m.2⟩
  left_inv j := Subtype.ext <| by
    obtain ⟨P, hP, hEq⟩ := exists_primeFilter_of_completeSupIrred e j.2
    dsimp only; rw [hEq, kappa_primeFilterInf e P hP, kappaInv_primeFilterSup e P hP]
  right_inv m := Subtype.ext <| by
    obtain ⟨P, hP, hEq⟩ := exists_primeFilter_of_completeInfIrred e m.2
    dsimp only; rw [hEq, kappaInv_primeFilterSup e P hP, kappa_primeFilterInf e P hP]
  map_rel_iff' {j₁ j₂} := by
    obtain ⟨P₁, hP₁, hj₁⟩ := exists_primeFilter_of_completeSupIrred e j₁.2
    obtain ⟨P₂, hP₂, hj₂⟩ := exists_primeFilter_of_completeSupIrred e j₂.2
    change kappa e j₁.1 ≤ kappa e j₂.1 ↔ j₁.1 ≤ j₂.1
    rw [hj₁, hj₂, kappa_primeFilterInf e P₁ hP₁, kappa_primeFilterInf e P₂ hP₂]
    rw [primeFilterInf_le_iff_not_le_primeFilterSup e P₁ hP₁,
      primeFilterInf_le_iff_not_le_primeFilterSup e P₂ hP₂, not_not]

@[simp, grind =]
lemma kappaIso_apply (e : BoundedLatticeHom A C) [IsCanonicalExtension e]
    (j : {j : C // CompleteSupIrred j}) : (kappaIso e j).1 = kappa e j.1 := rfl

@[simp, grind =]
lemma kappaIso_symm_apply (e : BoundedLatticeHom A C) [IsCanonicalExtension e]
    (m : {m : C // CompleteInfIrred m}) : ((kappaIso e).symm m).1 = kappaInv e m.1 := rfl

/-- Fundamental equivalence for `kappaIso`: `u ≤ (kappaIso e j).1 ↔ ¬ j.1 ≤ u`. -/
theorem IsCanonicalExtension.le_kappaIso_iff {e : BoundedLatticeHom A C} [IsCanonicalExtension e]
    {j : {j : C // CompleteSupIrred j}} {u : C} :
    u ≤ (kappaIso e j).1 ↔ ¬ j.1 ≤ u := by
  obtain ⟨P, hP, hj⟩ := exists_primeFilter_of_completeSupIrred e j.2
  rw [kappaIso_apply, hj, kappa_primeFilterInf e P hP]
  exact iff_not_comm.mp (primeFilterInf_le_iff_not_le_primeFilterSup e P hP)

/-- Fundamental equivalence for `(kappaIso e).symm`: `((kappaIso e).symm m).1 ≤ u ↔ ¬ u ≤ m.1`. -/
theorem IsCanonicalExtension.kappaIso_symm_le_iff {e : BoundedLatticeHom A C}
    [IsCanonicalExtension e] {m : {m : C // CompleteInfIrred m}} {u : C} :
    ((kappaIso e).symm m).1 ≤ u ↔ ¬ u ≤ m.1 := by
  obtain ⟨P, hP, hm⟩ := exists_primeFilter_of_completeInfIrred e m.2
  rw [kappaIso_symm_apply, hm, kappaInv_primeFilterSup e P hP]
  exact primeFilterInf_le_iff_not_le_primeFilterSup e P hP

/-! #### Uniqueness of canonical extensions up to unique `OrderIso` fixing `A` -/

private lemma primeFilterInf_le_iff_ge (e : BoundedLatticeHom A C) [IsCanonicalExtension e]
    {P Q : Order.PFilter A} (hP : P.IsPrime) :
    primeFilterInf e P ≤ primeFilterInf e Q ↔ Q ≤ P :=
  ⟨fun hle a haQ ↦ (primeFilterInf_le_embed_iff e P hP a).mp
      (hle.trans (sInf_le (Set.mem_image_of_mem e haQ))),
   fun hQP ↦ le_sInf fun _ ⟨_, haQ, ha⟩ ↦ ha ▸ sInf_le (Set.mem_image_of_mem e (hQP haQ))⟩

private lemma uniqueOrderIsoFun_eq_primeFilter {C₁ C₂ : Type*} [CompleteLattice C₁]
    [CompleteLattice C₂] (e₁ : BoundedLatticeHom A C₁) (e₂ : BoundedLatticeHom A C₂)
    [IsCanonicalExtension e₁] (u : C₁) :
    sSup {sInf {e₂ a | (a : A) (_ : j ≤ e₁ a)} |
        (j : C₁) (_ : CompleteSupIrred j) (_ : j ≤ u)} =
      sSup {primeFilterInf e₂ P | (P : Order.PFilter A) (_ : P.IsPrime)
        (_ : primeFilterInf e₁ P ≤ u)} := by
  refine congrArg sSup (Set.ext fun x ↦ ?_)
  have hP_eq : ∀ P : Order.PFilter A, P.IsPrime →
      sInf {e₂ a | (a : A) (_ : primeFilterInf e₁ P ≤ e₁ a)} = primeFilterInf e₂ P := by
    intro P hP; refine congrArg sInf (Set.ext fun y ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, (primeFilterInf_le_embed_iff e₁ P hP a).mp ha, h⟩,
      fun ⟨a, haP, h⟩ ↦ ⟨a, (primeFilterInf_le_embed_iff e₁ P hP a).mpr haP, h⟩⟩
  constructor
  · rintro ⟨j, hj, hju, rfl⟩
    obtain ⟨P, hP, rfl⟩ := exists_primeFilter_of_completeSupIrred e₁ hj
    exact ⟨P, hP, hju, (hP_eq P hP).symm⟩
  · rintro ⟨P, hP, hPu, rfl⟩
    exact ⟨primeFilterInf e₁ P, completeSupIrred_primeFilterInf e₁ P hP, hPu, hP_eq P hP⟩

/-- Auxiliary inversion identity for `IsCanonicalExtension.uniqueOrderIso`. -/
lemma IsCanonicalExtension.uniqueOrderIso_left_inv {C₁ C₂ : Type*} [CompleteLattice C₁]
    [CompleteLattice C₂] (e₁ : BoundedLatticeHom A C₁) (e₂ : BoundedLatticeHom A C₂)
    [IsCanonicalExtension e₁] [IsCanonicalExtension e₂] (u : C₁) :
    sSup {sInf {e₁ a | (a : A) (_ : j ≤ e₂ a)} | (j : C₂) (_ : CompleteSupIrred j)
      (_ : j ≤ sSup {sInf {e₂ a | (a : A) (_ : j' ≤ e₁ a)} |
        (j' : C₁) (_ : CompleteSupIrred j') (_ : j' ≤ u)})} = u := by
  rw [uniqueOrderIsoFun_eq_primeFilter e₁ e₂ u, uniqueOrderIsoFun_eq_primeFilter e₂ e₁]
  have hset : {primeFilterInf e₁ Q | (Q : Order.PFilter A) (_ : Q.IsPrime)
      (_ : primeFilterInf e₂ Q ≤ sSup {primeFilterInf e₂ P | (P : Order.PFilter A)
        (_ : P.IsPrime) (_ : primeFilterInf e₁ P ≤ u)})} =
      {primeFilterInf e₁ Q | (Q : Order.PFilter A) (_ : Q.IsPrime)
        (_ : primeFilterInf e₁ Q ≤ u)} := by
    ext x; constructor
    · rintro ⟨Q, hQ, hle, rfl⟩
      obtain ⟨_, ⟨P, _, hPu, rfl⟩, hQP⟩ := (IsCanonicalExtension.le_sSup_iff_of_completeSupIrred e₂
        (completeSupIrred_primeFilterInf e₂ Q hQ)).mp hle
      rw [primeFilterInf_le_iff_ge e₂ hQ, ← primeFilterInf_le_iff_ge e₁ hQ] at hQP
      exact ⟨Q, hQ, hQP.trans hPu, rfl⟩
    · rintro ⟨Q, hQ, hQu, hEq⟩; exact ⟨Q, hQ, le_sSup ⟨Q, hQ, hQu, rfl⟩, hEq⟩
  rw [hset]
  have hu := IsCanonicalExtension.isSupDense_completeSupIrred e₁
  rw [isSupDense_iff_eq_sSup] at hu
  refine Eq.trans (congrArg sSup (Set.ext fun x ↦ ?_)) (hu u).symm
  refine ⟨fun ⟨Q, hQ, hQu, hEq⟩ ↦ ⟨hEq ▸ completeSupIrred_primeFilterInf e₁ Q hQ, hEq ▸ hQu⟩,
    fun ⟨hx, hxu⟩ ↦ ?_⟩
  obtain ⟨Q, hQ, hEq⟩ := exists_primeFilter_of_completeSupIrred e₁ hx
  exact ⟨Q, hQ, hEq ▸ hxu, hEq.symm⟩

/-- Canonical order isomorphism between any two canonical extensions of `A`. -/
@[expose]
noncomputable def IsCanonicalExtension.uniqueOrderIso {C₁ C₂ : Type*} [CompleteLattice C₁]
    [CompleteLattice C₂] (e₁ : BoundedLatticeHom A C₁) (e₂ : BoundedLatticeHom A C₂)
    [IsCanonicalExtension e₁] [IsCanonicalExtension e₂] : C₁ ≃o C₂ where
  toFun u := sSup {sInf {e₂ a | (a : A) (_ : j ≤ e₁ a)} |
    (j : C₁) (_ : CompleteSupIrred j) (_ : j ≤ u)}
  invFun v := sSup {sInf {e₁ a | (a : A) (_ : j ≤ e₂ a)} |
    (j : C₂) (_ : CompleteSupIrred j) (_ : j ≤ v)}
  left_inv := IsCanonicalExtension.uniqueOrderIso_left_inv e₁ e₂
  right_inv := IsCanonicalExtension.uniqueOrderIso_left_inv e₂ e₁
  map_rel_iff' {u v} :=
    ⟨fun huv ↦ by
      rw [← IsCanonicalExtension.uniqueOrderIso_left_inv e₁ e₂ u,
        ← IsCanonicalExtension.uniqueOrderIso_left_inv e₁ e₂ v]
      exact sSup_le_sSup fun _ ⟨j, hj, hj', hEq⟩ ↦ ⟨j, hj, hj'.trans huv, hEq⟩,
     fun huv ↦ sSup_le_sSup fun _ ⟨j, hj, hj', hEq⟩ ↦ ⟨j, hj, hj'.trans huv, hEq⟩⟩

@[simp, grind =]
theorem IsCanonicalExtension.uniqueOrderIso_apply_embed {C₁ C₂ : Type*} [CompleteLattice C₁]
    [CompleteLattice C₂] (e₁ : BoundedLatticeHom A C₁) (e₂ : BoundedLatticeHom A C₂)
    [IsCanonicalExtension e₁] [IsCanonicalExtension e₂] (a : A) :
    IsCanonicalExtension.uniqueOrderIso e₁ e₂ (e₁ a) = e₂ a := by
  change sSup {sInf {e₂ b | (b : A) (_ : j ≤ e₁ b)} |
    (j : C₁) (_ : CompleteSupIrred j) (_ : j ≤ e₁ a)} = e₂ a
  rw [uniqueOrderIsoFun_eq_primeFilter e₁ e₂ (e₁ a)]
  have h2 := IsCanonicalExtension.isSupDense_completeSupIrred e₂
  rw [isSupDense_iff_eq_sSup] at h2
  refine Eq.trans (congrArg sSup (Set.ext fun x ↦ ?_)) (h2 (e₂ a)).symm
  constructor
  · rintro ⟨P, hP, hPa, rfl⟩
    exact ⟨completeSupIrred_primeFilterInf e₂ P hP,
      (primeFilterInf_le_embed_iff e₂ P hP a).mpr ((primeFilterInf_le_embed_iff e₁ P hP a).mp hPa)⟩
  · rintro ⟨hx, hxa⟩
    obtain ⟨P, hP, rfl⟩ := exists_primeFilter_of_completeSupIrred e₂ hx
    exact ⟨P, hP, (primeFilterInf_le_embed_iff e₁ P hP a).mpr
      ((primeFilterInf_le_embed_iff e₂ P hP a).mp hxa), rfl⟩

@[simp, grind =]
theorem IsCanonicalExtension.uniqueOrderIso_symm_apply_embed {C₁ C₂ : Type*} [CompleteLattice C₁]
    [CompleteLattice C₂] (e₁ : BoundedLatticeHom A C₁) (e₂ : BoundedLatticeHom A C₂)
    [IsCanonicalExtension e₁] [IsCanonicalExtension e₂] (a : A) :
    (IsCanonicalExtension.uniqueOrderIso e₁ e₂).symm (e₂ a) = e₁ a :=
  IsCanonicalExtension.uniqueOrderIso_apply_embed e₂ e₁ a

/-- Canonical extensions of `A` are unique up to unique `OrderIso` fixing `A`. -/
theorem IsCanonicalExtension.existsUnique_orderIso_fixing {C₁ C₂ : Type*} [CompleteLattice C₁]
    [CompleteLattice C₂] (e₁ : BoundedLatticeHom A C₁) (e₂ : BoundedLatticeHom A C₂)
    [IsCanonicalExtension e₁] [IsCanonicalExtension e₂] :
    ∃! φ : C₁ ≃o C₂, ∀ a : A, φ (e₁ a) = e₂ a := by
  refine ⟨IsCanonicalExtension.uniqueOrderIso e₁ e₂,
    IsCanonicalExtension.uniqueOrderIso_apply_embed e₁ e₂, fun φ hφ ↦ ?_⟩
  ext u
  have h1 := IsCanonicalExtension.isSupDense_completeSupIrred e₁
  rw [isSupDense_iff_eq_sSup] at h1
  have hφj : ∀ j : C₁, CompleteSupIrred j →
      φ j = sInf {e₂ a | (a : A) (_ : j ≤ e₁ a)} := fun j hj ↦ by
    have hj_cl := closedElems_eq_sInf e₁
      (IsCanonicalExtension.mem_closedElems_of_completeSupIrred hj)
    conv_lhs => rw [hj_cl, OrderIso.map_sInf, ← sInf_image]
    refine congrArg sInf (Set.ext fun y ↦ ?_)
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨a, ha, hy ▸ (hφ a).symm⟩,
      fun ⟨a, ha, hy⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, hy ▸ hφ a⟩⟩
  conv_lhs => rw [h1 u, OrderIso.map_sSup, ← sSup_image]
  change sSup (φ '' {j : C₁ | j ∈ {j | CompleteSupIrred j} ∧ j ≤ u}) =
    sSup {sInf {e₂ a | (a : A) (_ : j ≤ e₁ a)} |
      (j : C₁) (_ : CompleteSupIrred j) (_ : j ≤ u)}
  refine congrArg sSup (Set.ext fun y ↦ ?_)
  refine ⟨fun ⟨j, ⟨hj, hju⟩, hy⟩ ↦ ⟨j, hj, hju, (hφj j hj).symm.trans hy⟩,
    fun ⟨j, hj, hju, hy⟩ ↦ ⟨j, ⟨hj, hju⟩, (hφj j hj).trans hy⟩⟩

end GeneralTheory

end CanonicalExtension

end PaperLib.Order.DistributiveLattice
