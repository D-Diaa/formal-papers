module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SevenTetrahedra

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation

/-!
# Refutation of Blocked Seven-Vertex Hypergraphs in Dimensions Four, One, and Two

Completion of the pure-hypergraph refutations for `PreAbstractSimplicialComplex.IsBlockedTopFamily`
on `Fin 7` in dimensions `d = 4` (via complete bipartite cuts in the complement graph), `d = 1`
(via `\mathbb{Z}_2` boundary rank versus minimum vertex degree `2`), and `d = 2` (via `1`-skeleton
connectivity, Euler rank `f_2 + f_0 - 1 \le f_1`, odd-degree edge parity forcing `f_0 = 7, f_1 =
21, f_2 = 15`, and exclusion of `3`-triangle cones around the three degree-`3` edges), together
with a concrete `3`-edge cycle benchmark witness on `Fin 7`.

## Main declarations

- `PreAbstractSimplicialComplex.not_isBlockedTopFamily_four`,
  `PreAbstractSimplicialComplex.not_isBlockedTopFamily_one`,
  `PreAbstractSimplicialComplex.not_isBlockedTopFamily_two`.
- `PreAbstractSimplicialComplex.sevenTriangleCycle`,
  `PreAbstractSimplicialComplex.card_sevenTriangleCycle`,
  `PreAbstractSimplicialComplex.not_isBlockedTopFamily_one_sevenTriangleCycle`.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

open PaperLib.PreAbstractSimplicialComplex (IsBlockedTopFamily)

private theorem image_symm_image (e : Equiv.Perm (Fin 7)) (s : Finset (Fin 7)) :
    (s.image e).image e.symm = s := by
  ext x
  simp

private theorem subset_image_symm_iff (e : Equiv.Perm (Fin 7)) {s t : Finset (Fin 7)} :
    s ⊆ t.image e.symm ↔ s.image e ⊆ t :=
  ⟨fun h _ hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp (h hx)
    rw [← e.symm_apply_eq.mp hxy]
    exact hy',
   fun h x hx ↦ Finset.mem_image.mpr ⟨e x, h (Finset.mem_image_of_mem e hx),
    e.symm_apply_apply x⟩⟩

private theorem sum_card_filter_rel {α β : Type*} (A : Finset α) (B : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ a ∈ A, (B.filter (r a)).card) = ∑ b ∈ B, (A.filter (fun a ↦ r a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-! ### 1. Refutation of blocked `4`-dimensional (`5`-uniform) families on `Fin 7` -/

private theorem univ_erase_comm (x y : Fin 7) :
    (Finset.univ.erase x).erase y = (Finset.univ.erase y).erase x := by
  ext z
  simp [and_comm]

private theorem card_compl_two_eq {σ : Finset (Fin 7)} (hc : σ.card = 5) :
    ∃ u v : Fin 7, u ≠ v ∧ σ = (Finset.univ.erase u).erase v := by
  have hs : (Finset.univ \ σ).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ, Fintype.card_fin, hc]
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hs
  refine ⟨u, v, huv, Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun hx ↦ ⟨fun hxv ↦ ?_, fun hxu ↦ ?_⟩, fun ⟨hxv, hxu⟩ ↦ ?_⟩
  · exact (Finset.mem_sdiff.mp (by simp [heq, hxv] : x ∈ Finset.univ \ σ)).2 hx
  · exact (Finset.mem_sdiff.mp (by simp [heq, hxu] : x ∈ Finset.univ \ σ)).2 hx
  · by_contra hx
    have hm : x ∈ ({u, v} : Finset (Fin 7)) := heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_insert.mp hm).elim hxu (fun h2 ↦ hxv (Finset.mem_singleton.mp h2))

/-- No blocked `4`-dimensional (`5`-uniform) family exists on `Fin 7`: its `2`-element complements
form a graph in which every induced `3`-subset has `0`, `2`, or `3` edges, forcing a complete
bipartite cut whose `5`-simplices sum to a nontrivial `\mathbb{Z}_2` `4`-cycle. -/
theorem not_isBlockedTopFamily_four {F : Finset (Finset (Fin 7))}
    (h : IsBlockedTopFamily 4 F) : False := by
  have hev4 : ∀ k : Fin 4, Even (k.1 * (3 - k.1)) := by decide
  classical
  obtain ⟨σ₀, hσ₀⟩ := h.nonempty
  obtain ⟨u₀, v₀, huv₀, hσ₀_eq⟩ := card_compl_two_eq (h.card_eq hσ₀)
  let inE (x y : Fin 7) : Prop := x ≠ y ∧ (Finset.univ.erase x).erase y ∈ F
  have hinE_symm : ∀ {x y}, inE x y → inE y x := fun {x y} ⟨hne, hm⟩ ↦
    ⟨hne.symm, univ_erase_comm x y ▸ hm⟩
  let U : Finset (Fin 7) := Finset.univ.filter (fun x ↦ ¬ inE u₀ x)
  have hu₀U : u₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, fun h0 ↦ h0.1 rfl⟩
  have hv₀U : v₀ ∉ U := fun hm ↦ (Finset.mem_filter.mp hm).2 ⟨huv₀, hσ₀_eq ▸ hσ₀⟩
  have hcut : ∀ x ∈ U, ∀ y ∉ U, inE x y := fun x hxU y hyU ↦ by
    have hy_in : inE u₀ y := by
      by_contra hnot
      exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnot⟩)
    by_cases hxu : x = u₀
    · exact hxu ▸ hy_in
    · have hxy : x ≠ y := fun h_eq ↦ hyU (h_eq ▸ hxU)
      have hx_mem : x ∈ (Finset.univ.erase u₀).erase y :=
        Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
      obtain ⟨τ, hτF, hτne, hsub⟩ := h.ridge_two hy_in.2 hx_mem
      obtain ⟨a, b, hab, rfl⟩ := card_compl_two_eq (h.card_eq hτF)
      have hmem_triple : ∀ z : Fin 7, z = a ∨ z = b → z = u₀ ∨ z = y ∨ z = x := fun z hz ↦ by
        have hz_not : z ∉ (Finset.univ.erase a).erase b := by
          rcases hz with rfl | rfl
          · simp
          · simp
        by_contra hnot3
        push Not at hnot3
        exact hz_not (hsub (by simp [Finset.mem_erase, hnot3.1, hnot3.2.1, hnot3.2.2]))
      rcases hmem_triple a (Or.inl rfl) with rfl | rfl | rfl
      · rcases hmem_triple b (Or.inr rfl) with rfl | rfl | rfl
        · exact False.elim (hab rfl)
        · exact False.elim (hτne rfl)
        · exact False.elim ((Finset.mem_filter.mp hxU).2 ⟨hab, hτF⟩)
      · rcases hmem_triple b (Or.inr rfl) with rfl | rfl | rfl
        · exact False.elim (hτne (univ_erase_comm a b))
        · exact False.elim (hab rfl)
        · exact hinE_symm ⟨hab, hτF⟩
      · rcases hmem_triple b (Or.inr rfl) with rfl | rfl | rfl
        · exact False.elim ((Finset.mem_filter.mp hxU).2 (hinE_symm ⟨hab, hτF⟩))
        · exact ⟨hab, hτF⟩
        · exact False.elim (hab rfl)
  let cutFn (p : Fin 7 × Fin 7) : Finset (Fin 7) := (Finset.univ.erase p.1).erase p.2
  let C : Finset (Finset (Fin 7)) := (U ×ˢ Uᶜ).image cutFn
  have hCF : C ⊆ F := fun σ hσ ↦ by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hxU, hyUc⟩ := Finset.mem_product.mp hxy
    exact (hcut x hxU y (Finset.mem_compl.mp hyUc)).2
  obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle hCF ⟨cutFn (u₀, v₀),
    Finset.mem_image_of_mem cutFn (Finset.mem_product.mpr ⟨hu₀U, Finset.mem_compl.mpr hv₀U⟩)⟩
  have hinj_cut : ∀ p₁ ∈ U ×ˢ Uᶜ, ∀ p₂ ∈ U ×ˢ Uᶜ, cutFn p₁ = cutFn p₂ → p₁ = p₂ := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp h₂
    have hy₁' : y₁ ∉ U := Finset.mem_compl.mp hy₁
    have hy₂' : y₂ ∉ U := Finset.mem_compl.mp hy₂
    have hmem_c : ∀ z : Fin 7, z ∉ cutFn (x₂, y₂) → z = y₂ ∨ z = x₂ := fun z hz ↦ by
      by_contra hne2
      push Not at hne2
      exact hz (Finset.mem_erase.mpr ⟨hne2.1, Finset.mem_erase.mpr ⟨hne2.2, Finset.mem_univ z⟩⟩)
    have hx₁_eq : x₁ = y₂ ∨ x₁ = x₂ := hmem_c x₁ (by simp [← heq, cutFn])
    have hy₁_eq : y₁ = y₂ ∨ y₁ = x₂ := hmem_c y₁ (by simp [← heq, cutFn])
    exact Prod.ext (hx₁_eq.resolve_left fun hbad ↦ hy₂' (hbad ▸ hx₁))
      (hy₁_eq.resolve_right fun hbad ↦ hy₁' (hbad ▸ hx₂))
  let T := Finset.univ \ ρ
  have hTc : T.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ρ), Finset.card_univ, Fintype.card_fin, hρc]
  have hfilt_eq : C.filter (fun σ ↦ ρ ⊆ σ) = ((T ∩ U) ×ˢ (T ∩ Uᶜ)).image cutFn := by
    ext σ
    simp only [C, Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨⟨⟨x, y⟩, hp, h_eq⟩, hsub⟩ ↦ ?_, fun ⟨⟨x, y⟩, hp, h_eq⟩ ↦ ?_⟩
    · subst h_eq
      obtain ⟨hxU, hyUc⟩ := Finset.mem_product.mp hp
      exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, fun hx ↦ by simpa [cutFn] using hsub hx⟩, hxU⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ y, fun hy ↦ by simpa [cutFn] using hsub hy⟩, hyUc⟩⟩, rfl⟩
    · subst h_eq
      obtain ⟨hxTU, hyTUc⟩ := Finset.mem_product.mp hp
      obtain ⟨hxT, hxU⟩ := Finset.mem_inter.mp hxTU
      obtain ⟨hyT, hyUc⟩ := Finset.mem_inter.mp hyTUc
      refine ⟨⟨(x, y), Finset.mem_product.mpr ⟨hxU, hyUc⟩, rfl⟩, fun z hz ↦ ?_⟩
      simp only [cutFn, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hzy ↦ (Finset.mem_sdiff.mp hyT).2 (hzy ▸ hz),
        fun hzx ↦ (Finset.mem_sdiff.mp hxT).2 (hzx ▸ hz)⟩
  have hinj_T : Set.InjOn cutFn (((T ∩ U) ×ˢ (T ∩ Uᶜ) : Finset _) : Set _) :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ hinj_cut p₁
      (Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hp₁).1).2,
        (Finset.mem_inter.mp (Finset.mem_product.mp hp₁).2).2⟩) p₂
      (Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hp₂).1).2,
        (Finset.mem_inter.mp (Finset.mem_product.mp hp₂).2).2⟩) heq
  have hcard_cut : (C.filter (fun σ ↦ ρ ⊆ σ)).card = (T ∩ U).card * (T ∩ Uᶜ).card := by
    rw [hfilt_eq, Finset.card_image_of_injOn hinj_T, Finset.card_product]
  have hsum_T : (T ∩ U).card + (T ∩ Uᶜ).card = 3 := by
    have hunion : (T ∩ U) ∪ (T ∩ Uᶜ) = T := Finset.ext fun z ↦ by
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      exact ⟨fun h1 ↦ h1.elim And.left And.left,
        fun hzT ↦ if hzU : z ∈ U then Or.inl ⟨hzT, hzU⟩ else Or.inr ⟨hzT, hzU⟩⟩
    have hdisj : Disjoint (T ∩ U) (T ∩ Uᶜ) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hTc]
  have heven : Even ((T ∩ U).card * (T ∩ Uᶜ).card) := by
    rw [show (T ∩ Uᶜ).card = 3 - (T ∩ U).card by omega]
    exact hev4 ⟨(T ∩ U).card, by omega⟩
  rw [hcard_cut] at hodd
  exact Nat.not_odd_iff_even.mpr heven hodd

/-! #### Refutation for `d = 1` and `d = 2` via `ZMod 2` boundary rank and edge parity -/

private def incBoundary (F R : Finset (Finset (Fin 7))) :
    (F → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2) where
  toFun c r := ∑ s : F, if r.1 ⊆ s.1 then c s else 0
  map_add' c₁ c₂ := funext fun r ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r.1 ⊆ s.1
    · simp [hrs]
    · simp [hrs]
  map_smul' a c := funext fun r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r.1 ⊆ s.1
    · simp [hrs]
    · simp [hrs]

private theorem ker_incBoundary_eq_bot {d : ℕ} {F : Finset (Finset (Fin 7))}
    (h : IsBlockedTopFamily d F) (R : Finset (Finset (Fin 7)))
    (hR : ∀ σ ∈ F, ∀ ρ : Finset (Fin 7), ρ.card = d → ρ ⊆ σ → ρ ∈ R) :
    LinearMap.ker (incBoundary F R) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro c hc
  by_contra hc_ne
  have hex : ∃ s : F, c s ≠ 0 := by
    by_contra hall0
    push Not at hall0
    exact hc_ne (funext hall0)
  let C : Finset (Finset (Fin 7)) := (Finset.univ.filter (fun s : F ↦ c s ≠ 0)).image Subtype.val
  have hCF : C ⊆ F := fun σ hσ ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hσ
    exact s.2
  obtain ⟨s₀, hs₀⟩ := hex
  obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle hCF
    ⟨s₀.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩)⟩
  by_cases hρ_sub : ∃ σ ∈ C, ρ ⊆ σ
  · obtain ⟨σ₁, hσ₁C, hρσ₁⟩ := hρ_sub
    have hval := congrFun hc ⟨ρ, hR σ₁ (hCF hσ₁C) ρ hρc hρσ₁⟩
    change (∑ s : F, if ρ ⊆ s.1 then c s else 0) = 0 at hval
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h1 : (∑ s : F, if ρ ⊆ s.1 then c s else (0 : ZMod 2)) =
        ∑ s ∈ Finset.univ.filter (fun s : F ↦ c s ≠ 0 ∧ ρ ⊆ s.1), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hcs : c s = 0
      · simp [hcs]
      · rw [(h01 (c s)).resolve_left hcs]
        simp
    have hcard : (Finset.univ.filter (fun s : F ↦ c s ≠ 0 ∧ ρ ⊆ s.1)).card =
        (C.filter (fun σ ↦ ρ ⊆ σ)).card :=
      Finset.card_bij (fun s _ ↦ s.1)
        (fun s hs ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.1⟩), (Finset.mem_filter.mp hs).2.2⟩)
        (fun _ _ _ _ h1 ↦ Subtype.ext h1)
        (fun _ hσ ↦ by
          obtain ⟨hσC, hρσ⟩ := Finset.mem_filter.mp hσ
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hσC
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2, hρσ⟩,
            rfl⟩)
    rw [h1, Finset.sum_const, nsmul_one, hcard] at hval
    obtain ⟨q, hq⟩ := hodd
    rw [hq, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, Nat.cast_one] at hval
    exact one_ne_zero hval
  · push Not at hρ_sub
    rw [Finset.filter_eq_empty_iff.mpr hρ_sub, Finset.card_empty] at hodd
    exact Nat.not_odd_zero hodd

/-- No blocked `1`-dimensional (`2`-uniform) graph exists on `Fin 7`. -/
theorem not_isBlockedTopFamily_one {F : Finset (Finset (Fin 7))}
    (h : IsBlockedTopFamily 1 F) : False := by
  let V : Finset (Fin 7) := Finset.univ.filter (fun v ↦ ∃ e ∈ F, v ∈ e)
  let R : Finset (Finset (Fin 7)) := V.image (fun v ↦ ({v} : Finset (Fin 7)))
  have hR : ∀ e ∈ F, ∀ ρ : Finset (Fin 7), ρ.card = 1 → ρ ⊆ e → ρ ∈ R := fun e he ρ hρc hρe ↦ by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hρc
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, e, he, hρe (Finset.mem_singleton_self v)⟩)
  let bd₁ := incBoundary F R
  have hker : LinearMap.ker bd₁ = ⊥ := ker_incBoundary_eq_bot h R hR
  let ε : (R → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g ↦ ∑ r : R, g r
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun a g ↦ by simp [Finset.mul_sum] }
  obtain ⟨e₀, he₀⟩ := h.nonempty
  obtain ⟨u₀, v₀, _, he₀_eq⟩ := Finset.card_eq_two.mp (h.card_eq he₀)
  have hu₀R : ({u₀} : Finset (Fin 7)) ∈ R := hR e₀ he₀ {u₀} (Finset.card_singleton u₀)
    (Finset.singleton_subset_iff.mpr (he₀_eq ▸ Finset.mem_insert_self u₀ {v₀}))
  have hε_surj : Function.Surjective ε := fun a ↦
    ⟨fun r ↦ if r = ⟨{u₀}, hu₀R⟩ then a else 0, by simp [ε]⟩
  have hrange_le : LinearMap.range bd₁ ≤ LinearMap.ker ε := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change (∑ r : R, ∑ s : F, if r.1 ⊆ s.1 then c s else 0) = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp (h.card_eq s.2)
    have haR : ({a} : Finset (Fin 7)) ∈ R := hR s.1 s.2 {a} (Finset.card_singleton a)
      (Finset.singleton_subset_iff.mpr (hs_eq ▸ Finset.mem_insert_self a {b}))
    have hbR : ({b} : Finset (Fin 7)) ∈ R := hR s.1 s.2 {b} (Finset.card_singleton b)
      (Finset.singleton_subset_iff.mpr (by simp [hs_eq]))
    have hfilt : (Finset.univ.filter (fun r : R ↦ r.1 ⊆ s.1)) = {⟨{a}, haR⟩, ⟨{b}, hbR⟩} := by
      ext r
      obtain ⟨w, -, hw_eq⟩ := Finset.mem_image.mp r.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      rw [← hw_eq, hs_eq, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
      simp [Finset.singleton_inj]
    have hne_ab : (⟨{a}, haR⟩ : R) ≠ ⟨{b}, hbR⟩ := fun h1 ↦
      hab (Finset.singleton_injective (congrArg Subtype.val h1))
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne_ab]
    exact CharTwo.add_self_eq_zero (c s)
  have hdim_ε := LinearMap.finrank_range_add_finrank_ker ε
  rw [LinearMap.range_eq_top.mpr hε_surj, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_coe] at hdim_ε
  have hdim_bd := LinearMap.finrank_range_add_finrank_ker bd₁
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_coe] at hdim_bd
  have hRV : R.card = V.card :=
    Finset.card_image_of_injective _ fun _ _ h1 ↦ Finset.singleton_injective h1
  have hle_FV : F.card ≤ V.card - 1 := by
    have := Submodule.finrank_mono hrange_le
    omega
  have hsum_eq := sum_card_filter_rel V F (fun v e ↦ v ∈ e)
  have hrhs : (∑ e ∈ F, (V.filter (fun v ↦ v ∈ e)).card) = 2 * F.card := by
    have he2 : ∀ e ∈ F, (V.filter (fun v ↦ v ∈ e)).card = 2 := fun e he ↦ by
      rw [show V.filter (fun v ↦ v ∈ e) = e from Finset.ext fun v ↦
        ⟨fun h1 ↦ (Finset.mem_filter.mp h1).2,
          fun hve ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he, hve⟩, hve⟩⟩, h.card_eq he]
    rw [Finset.sum_congr rfl he2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hlhs : 2 * V.card ≤ ∑ v ∈ V, (F.filter (fun e ↦ v ∈ e)).card := by
    have hv2 : ∀ v ∈ V, 2 ≤ (F.filter (fun e ↦ v ∈ e)).card := fun v hv ↦ by
      obtain ⟨_, e₁, he₁, hve₁⟩ := Finset.mem_filter.mp hv
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (h.card_eq he₁)
      obtain ⟨x, hx1, hxv⟩ : ∃ x ∈ e₁, x ≠ v := by
        rcases Finset.mem_insert.mp (heq ▸ hve₁) with rfl | hvb
        · exact ⟨b, by simp [heq], hab.symm⟩
        · exact ⟨a, by simp [heq], Finset.mem_singleton.mp hvb ▸ hab⟩
      obtain ⟨e₂, he₂, he₂ne, hsub⟩ := h.ridge_two he₁ hx1
      have hve₂ : v ∈ e₂ := hsub (Finset.mem_erase.mpr ⟨hxv.symm, hve₁⟩)
      exact (Finset.card_pair he₂ne.symm) ▸ Finset.card_le_card (fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact Finset.mem_filter.mpr ⟨he₁, hve₁⟩
        · exact Finset.mem_singleton.mp he' ▸ Finset.mem_filter.mpr ⟨he₂, hve₂⟩)
    exact (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : 2 * V.card = ∑ _ ∈ V, 2) ▸
      Finset.sum_le_sum hv2
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ u₀, e₀, he₀, he₀_eq ▸ Finset.mem_insert_self u₀ {v₀}⟩⟩
  omega

private theorem d2_sub_012_iff :
    ∀ u v : Fin 7, u ≠ v →
      (({u, v} : Finset (Fin 7)) ⊆ {0, 1, 2} ↔
        ({u, v} : Finset (Fin 7)) ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7)))) := by
  decide

private theorem d2_cone_counts :
    ∀ w₀ u v : Fin 7, w₀ ∈ ({3, 4, 5, 6} : Finset (Fin 7)) → u ≠ v →
      let O : Finset (Finset (Fin 7)) := {{0, 1}, {0, 2}, {1, 2}}
      let Tw : Finset (Finset (Fin 7)) := {{w₀, 0, 1}, {w₀, 0, 2}, {w₀, 1, 2}}
      Tw.card = 3 ∧
      (({u, v} : Finset (Fin 7)) ∈ O → (Tw.filter (fun t ↦ {u, v} ⊆ t)).card = 1) ∧
      (({u, v} : Finset (Fin 7)) ∉ O →
        (Tw.filter (fun t ↦ {u, v} ⊆ t)).card = 0 ∨
          (Tw.filter (fun t ↦ {u, v} ⊆ t)).card = 2) := by
  decide

private theorem exists_perm_three {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ π : Equiv.Perm (Fin 7), π a = 0 ∧ π b = 1 ∧ π c = 2 := by
  let π₁ : Equiv.Perm (Fin 7) := Equiv.swap a 0
  have h1b : π₁ b ≠ 0 := fun h ↦ hab (π₁.injective ((Equiv.swap_apply_left a 0).trans h.symm))
  let π₂ : Equiv.Perm (Fin 7) := π₁.trans (Equiv.swap (π₁ b) 1)
  have h2a : π₂ a = 0 := by
    simp [π₂, π₁, Equiv.swap_apply_of_ne_of_ne h1b.symm (by decide : (0 : Fin 7) ≠ 1)]
  have h2b : π₂ b = 1 := by simp [π₂]
  have h2c0 : π₂ c ≠ 0 := fun h ↦ hac (π₂.injective (h2a.trans h.symm))
  have h2c1 : π₂ c ≠ 1 := fun h ↦ hbc (π₂.injective (h2b.trans h.symm))
  refine ⟨π₂.trans (Equiv.swap (π₂ c) 2), ?_, ?_, by simp⟩
  · simp [h2a, Equiv.swap_apply_of_ne_of_ne h2c0.symm (by decide : (0 : Fin 7) ≠ 2)]
  · simp [h2b, Equiv.swap_apply_of_ne_of_ne h2c1.symm (by decide : (1 : Fin 7) ≠ 2)]

private theorem card_cone_four {F : Finset (Finset (Fin 7))} (h : IsBlockedTopFamily 2 F)
    (h012 : ({0, 1, 2} : Finset (Fin 7)) ∉ F) {e : Finset (Fin 7)}
    (he_sub : e ⊆ {0, 1, 2}) (he_card : e.card = 2)
    (hd3 : (F.filter (fun t ↦ e ⊆ t)).card = 3) :
    (({3, 4, 5, 6} : Finset (Fin 7)).filter (fun w ↦ insert w e ∈ F)).card = 3 := by
  have hW_iff : ∀ w : Fin 7, w ∈ ({3, 4, 5, 6} : Finset (Fin 7)) ↔
      w ∉ ({0, 1, 2} : Finset (Fin 7)) := by decide
  rw [← hd3]
  refine Finset.card_bij (fun w _ ↦ insert w e)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.subset_insert _ _⟩)
    (fun w₁ hw₁ _ _ h_eq ↦
      (Finset.mem_insert.mp (h_eq ▸ Finset.mem_insert_self w₁ e)).resolve_right
        fun hm ↦ (hW_iff w₁).mp (Finset.mem_filter.mp hw₁).1 (he_sub hm))
    (fun t ht ↦ ?_)
  obtain ⟨htF, het⟩ := Finset.mem_filter.mp ht
  have hc1 : (t \ e).card = 1 := by rw [Finset.card_sdiff_of_subset het, h.card_eq htF, he_card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨hwt, hwe⟩ := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
  have ht_ins : insert w e = t := Finset.eq_of_subset_of_card_le (Finset.insert_subset hwt het)
    (by rw [h.card_eq htF, Finset.card_insert_of_notMem hwe, he_card])
  have hwW : w ∈ ({3, 4, 5, 6} : Finset (Fin 7)) := (hW_iff w).mpr fun hw012 ↦ h012
    (Finset.eq_of_subset_of_card_le (ht_ins ▸ Finset.insert_subset hw012 he_sub)
      (by rw [show ({0, 1, 2} : Finset (Fin 7)).card = 3 from rfl, h.card_eq htF]) ▸ htF)
  exact ⟨w, Finset.mem_filter.mpr ⟨hwW, ht_ins.symm ▸ htF⟩, ht_ins⟩

private theorem not_isBlockedTopFamily_two_std {F : Finset (Finset (Fin 7))}
    (h : IsBlockedTopFamily 2 F) (hF15 : F.card = 15)
    (hdeg : ∀ e ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2,
      (F.filter (fun t ↦ e ⊆ t)).card =
        if e ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))) then 3 else 2) :
    False := by
  let O0 : Finset (Finset (Fin 7)) := {{0, 1}, {0, 2}, {1, 2}}
  by_cases h012 : ({0, 1, 2} : Finset (Fin 7)) ∈ F
  · let C := F.erase {0, 1, 2}
    have hCpos : 0 < C.card := by
      rw [Finset.card_erase_of_mem h012, hF15]
      omega
    obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle (Finset.erase_subset _ _) (Finset.card_pos.mp hCpos)
    have hρE : ρ ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ ρ, hρc⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hρc
    have hiff := d2_sub_012_iff u v huv
    have hc2 : (C.filter (fun t ↦ {u, v} ⊆ t)).card = 2 := by
      by_cases hsub : ({u, v} : Finset (Fin 7)) ⊆ {0, 1, 2}
      · rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨h012, hsub⟩),
          hdeg {u, v} hρE, ite_eq_left (hiff.mp hsub)]
      · rw [Finset.filter_erase,
          Finset.erase_eq_of_notMem (fun hm ↦ hsub (Finset.mem_filter.mp hm).2),
          hdeg {u, v} hρE, ite_eq_right (fun ho ↦ hsub (hiff.mpr ho))]
    rw [hc2] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
  · let W : Finset (Fin 7) := {3, 4, 5, 6}
    have hc01 : (W.filter (fun w ↦ {w, 0, 1} ∈ F)).card = 3 :=
      card_cone_four h h012 (by decide) rfl
        (by rw [hdeg {0, 1} (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩),
          ite_eq_left (by simp)])
    have hc02 : (W.filter (fun w ↦ {w, 0, 2} ∈ F)).card = 3 :=
      card_cone_four h h012 (by decide) rfl
        (by rw [hdeg {0, 2} (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩),
          ite_eq_left (by simp)])
    have hc12 : (W.filter (fun w ↦ {w, 1, 2} ∈ F)).card = 3 :=
      card_cone_four h h012 (by decide) rfl
        (by rw [hdeg {1, 2} (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩),
          ite_eq_left (by simp)])
    let cnt (w : Fin 7) : ℕ :=
      (if ({w, 0, 1} : Finset (Fin 7)) ∈ F then 1 else 0) +
        (if ({w, 0, 2} : Finset (Fin 7)) ∈ F then 1 else 0) +
        (if ({w, 1, 2} : Finset (Fin 7)) ∈ F then 1 else 0)
    have hsum9 : ∑ w ∈ W, cnt w = 9 := by
      simp only [cnt, Finset.sum_add_distrib, ← Finset.card_filter, hc01, hc02, hc12]
    have hex_w₀ : ∃ w₀ ∈ W, 3 ≤ cnt w₀ := by
      by_contra hall2
      push Not at hall2
      have hle8 : ∑ w ∈ W, cnt w ≤ ∑ _ ∈ W, 2 :=
        Finset.sum_le_sum fun w hw ↦ Nat.le_of_lt_succ (hall2 w hw)
      have hW4 : (∑ _ ∈ W, 2) = 8 := rfl
      omega
    obtain ⟨w₀, hw₀W, hw₀3⟩ := hex_w₀
    have hmem_of_ite : ∀ (p : Prop) [Decidable p] (b c : ℕ),
        b ≤ 1 → c ≤ 1 → 3 ≤ (if p then 1 else 0) + b + c → p := fun p _ b c hb hc h3 ↦ by
      by_contra hp
      rw [ite_eq_right hp] at h3
      omega
    have hb1 : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ ↦ by
      split_ifs
      all_goals omega
    have hw01 : ({w₀, 0, 1} : Finset (Fin 7)) ∈ F :=
      hmem_of_ite (({w₀, 0, 1} : Finset (Fin 7)) ∈ F) _ _
        (hb1 (({w₀, 0, 2} : Finset (Fin 7)) ∈ F))
        (hb1 (({w₀, 1, 2} : Finset (Fin 7)) ∈ F)) (by
          dsimp only [cnt] at hw₀3
          omega)
    have hw02 : ({w₀, 0, 2} : Finset (Fin 7)) ∈ F :=
      hmem_of_ite (({w₀, 0, 2} : Finset (Fin 7)) ∈ F) _ _
        (hb1 (({w₀, 0, 1} : Finset (Fin 7)) ∈ F))
        (hb1 (({w₀, 1, 2} : Finset (Fin 7)) ∈ F)) (by
          dsimp only [cnt] at hw₀3
          omega)
    have hw12 : ({w₀, 1, 2} : Finset (Fin 7)) ∈ F :=
      hmem_of_ite (({w₀, 1, 2} : Finset (Fin 7)) ∈ F) _ _
        (hb1 (({w₀, 0, 1} : Finset (Fin 7)) ∈ F))
        (hb1 (({w₀, 0, 2} : Finset (Fin 7)) ∈ F)) (by
          dsimp only [cnt] at hw₀3
          omega)
    let Tw : Finset (Finset (Fin 7)) := {{w₀, 0, 1}, {w₀, 0, 2}, {w₀, 1, 2}}
    have hTwF : Tw ⊆ F := fun t ht ↦ by
      simp only [Tw, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hw01
      · exact hw02
      · exact hw12
    have hTw3 : Tw.card = 3 := (d2_cone_counts w₀ 0 1 hw₀W (by decide)).1
    let C := F \ Tw
    have hCpos : 0 < C.card := by
      rw [Finset.card_sdiff_of_subset hTwF, hF15, hTw3]
      omega
    obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle Finset.sdiff_subset (Finset.card_pos.mp hCpos)
    have hρE : ρ ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ ρ, hρc⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hρc
    have hC_filt : C.filter (fun t ↦ {u, v} ⊆ t) =
        (F.filter (fun t ↦ {u, v} ⊆ t)) \ (Tw.filter (fun t ↦ {u, v} ⊆ t)) := Finset.ext fun t ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hC_filt, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hTwF),
      hdeg {u, v} hρE] at hodd
    have hcnt := d2_cone_counts w₀ u v hw₀W huv
    by_cases huvO : ({u, v} : Finset (Fin 7)) ∈ O0
    · rw [ite_eq_left huvO, hcnt.2.1 huvO] at hodd
      exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
    · rw [ite_eq_right huvO] at hodd
      rcases hcnt.2.2 huvO with h0 | h2
      · rw [h0] at hodd
        exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
      · rw [h2] at hodd
        exact Nat.not_odd_zero hodd

/-- No blocked `2`-dimensional (`3`-uniform) hypergraph exists on `Fin 7`. -/
theorem not_isBlockedTopFamily_two {F : Finset (Finset (Fin 7))}
    (h : IsBlockedTopFamily 2 F) : False := by
  have hchar2 : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := by decide
  classical
  let E : Finset (Finset (Fin 7)) :=
    (Finset.univ.powersetCard 2).filter (fun e ↦ ∃ t ∈ F, e ⊆ t)
  let V : Finset (Fin 7) := Finset.univ.filter (fun v ↦ ∃ t ∈ F, v ∈ t)
  have hE_card : ∀ e ∈ E, e.card = 2 := fun e he ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hEV : ∀ e ∈ E, ∀ v ∈ e, v ∈ V := fun e he v hve ↦ by
    obtain ⟨_, t, ht, het⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, ht, het hve⟩
  have hE_choose : E.card ≤ V.card.choose 2 :=
    (Finset.card_le_card (fun e he ↦ Finset.mem_powersetCard.mpr
      ⟨fun v hv ↦ hEV e he v hv, hE_card e he⟩)).trans (Finset.card_powersetCard 2 V).le
  have hR2 : ∀ t ∈ F, ∀ ρ : Finset (Fin 7), ρ.card = 2 → ρ ⊆ t → ρ ∈ E := fun t ht ρ hρc hρt ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ ρ, hρc⟩, t, ht, hρt⟩
  let adj (x y : Fin 7) : Prop := ({x, y} : Finset (Fin 7)) ∈ E
  have hadj_symm : ∀ {x y}, adj x y → adj y x := fun {x y} hxy ↦ by
    change ({y, x} : Finset (Fin 7)) ∈ E
    rwa [Finset.pair_comm]
  have hadj_ne : ∀ {x y}, adj x y → x ≠ y := fun {x y} hxy h_eq ↦ by
    have hc := hE_card {x, y} hxy
    subst h_eq
    simp at hc
  have hcomp4 : ∀ v₀ ∈ V, 4 ≤ (V.filter (Relation.ReflTransGen adj v₀)).card := fun v₀ hv₀ ↦ by
    obtain ⟨_, t₀, ht₀, hv₀t₀⟩ := Finset.mem_filter.mp hv₀
    have hc_er : 0 < (t₀.erase v₀).card := by
      rw [Finset.card_erase_of_mem hv₀t₀, h.card_eq ht₀]
      omega
    obtain ⟨a, ha_er⟩ := Finset.card_pos.mp hc_er
    obtain ⟨hav₀, hat₀⟩ := Finset.mem_erase.mp ha_er
    obtain ⟨t₁, ht₁, ht₁ne, hsub₁⟩ := h.ridge_two ht₀ hv₀t₀
    have hadj_va : adj v₀ a := hR2 t₀ ht₀ {v₀, a} (Finset.card_pair hav₀.symm)
      (Finset.insert_subset hv₀t₀ (Finset.singleton_subset_iff.mpr hat₀))
    have hc4 : 4 ≤ (t₀ ∪ t₁).card := by
      have hlt := Finset.card_lt_card (lt_of_le_of_ne Finset.subset_union_left
        fun (heq : t₀ = t₀ ∪ t₁) ↦ ht₁ne (Finset.eq_of_subset_of_card_le
          (heq.symm ▸ Finset.subset_union_right)
          (by rw [h.card_eq ht₀, h.card_eq ht₁])))
      rw [h.card_eq ht₀] at hlt
      omega
    refine hc4.trans (Finset.card_le_card fun z hz ↦ ?_)
    rcases Finset.mem_union.mp hz with hzt₀ | hzt₁
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, t₀, ht₀, hzt₀⟩, ?_⟩
      exact if hzv : z = v₀ then hzv ▸ Relation.ReflTransGen.refl
        else Relation.ReflTransGen.single (hR2 t₀ ht₀ {v₀, z} (Finset.card_pair (Ne.symm hzv))
          (Finset.insert_subset hv₀t₀ (Finset.singleton_subset_iff.mpr hzt₀)))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, t₁, ht₁, hzt₁⟩, ?_⟩
      exact if hza : z = a then hza ▸ Relation.ReflTransGen.single hadj_va
        else (Relation.ReflTransGen.single hadj_va).tail
          (hR2 t₁ ht₁ {a, z} (Finset.card_pair (Ne.symm hza))
            (Finset.insert_subset (hsub₁ ha_er) (Finset.singleton_subset_iff.mpr hzt₁)))
  have hrt_symm : ∀ {x y}, Relation.ReflTransGen adj x y → Relation.ReflTransGen adj y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hadj_symm hbc)).trans ih
  have hconn : ∀ u ∈ V, ∀ w ∈ V, Relation.ReflTransGen adj u w := fun u hu w hw ↦ by
    by_contra hnot
    have hdisj : Disjoint (V.filter (Relation.ReflTransGen adj u))
        (V.filter (Relation.ReflTransGen adj w)) :=
      Finset.disjoint_left.mpr fun _ hz1 hz2 ↦
        hnot ((Finset.mem_filter.mp hz1).2.trans (hrt_symm (Finset.mem_filter.mp hz2).2))
    have hle7 : ((V.filter (Relation.ReflTransGen adj u)) ∪
        (V.filter (Relation.ReflTransGen adj w))).card ≤ V.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hV7 : V.card ≤ 7 := (Finset.card_le_univ V).trans (by simp)
    rw [Finset.card_union_of_disjoint hdisj] at hle7
    have := hcomp4 u hu
    have := hcomp4 w hw
    omega
  have hpair_vt : ∀ t ∈ F, ∀ v ∈ t, ∃ (e₁ e₂ : E), e₁ ≠ e₂ ∧
      Finset.univ.filter (fun e : E ↦ v ∈ e.1 ∧ e.1 ⊆ t) = {e₁, e₂} := fun t ht v hvt ↦ by
    have hc_er : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, h.card_eq ht]
    obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp hc_er
    have ha_er : a ∈ t.erase v := her_eq ▸ Finset.mem_insert_self a {b}
    have hb_er : b ∈ t.erase v := her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hat : a ∈ t := Finset.erase_subset _ _ ha_er
    have hbt : b ∈ t := Finset.erase_subset _ _ hb_er
    have hav : a ≠ v := (Finset.mem_erase.mp ha_er).1
    have hbv : b ≠ v := (Finset.mem_erase.mp hb_er).1
    have he1 : ({v, a} : Finset (Fin 7)) ∈ E := hR2 t ht {v, a} (Finset.card_pair hav.symm)
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hat))
    have he2 : ({v, b} : Finset (Fin 7)) ∈ E := hR2 t ht {v, b} (Finset.card_pair hbv.symm)
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hbt))
    have hne_p : (⟨{v, a}, he1⟩ : E) ≠ ⟨{v, b}, he2⟩ := fun h1 ↦ by
      have hval : ({v, a} : Finset (Fin 7)) = {v, b} := congrArg Subtype.val h1
      have hm : a ∈ ({v, b} : Finset (Fin 7)) :=
        hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
      exact (Finset.mem_insert.mp hm).elim hav (fun h2 ↦ hab (Finset.mem_singleton.mp h2))
    refine ⟨⟨{v, a}, he1⟩, ⟨{v, b}, he2⟩, hne_p, Finset.ext fun e ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    refine ⟨fun ⟨hve, het⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hc1 : (e.1.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hE_card e.1 e.2]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
      have hze : z ∈ e.1.erase v := hz_eq ▸ Finset.mem_singleton_self z
      have hzt : z ∈ t.erase v := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hze).1, het (Finset.erase_subset _ _ hze)⟩
      have he_eq : e.1 = {v, z} := by rw [← Finset.insert_erase hve, hz_eq]
      rw [her_eq, Finset.mem_insert, Finset.mem_singleton] at hzt
      exact hzt.elim (fun hza ↦ hza ▸ Or.inl he_eq) (fun hzb ↦ hzb ▸ Or.inr he_eq)
    · rcases hmem with heq | heq
      · rw [heq]
        exact ⟨by simp, Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hat)⟩
      · rw [heq]
        exact ⟨by simp, Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hbt)⟩
  let bd₂ := incBoundary F E
  let bd₁ : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun g v ↦ ∑ e : E, if v.1 ∈ e.1 then g e else 0
      map_add' := fun g₁ g₂ ↦ funext fun v ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hve : v.1 ∈ e.1
        · simp [hve]
        · simp [hve]
      map_smul' := fun a g ↦ funext fun v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hve : v.1 ∈ e.1
        · simp [hve]
        · simp [hve] }
  have hker₂ : LinearMap.ker bd₂ = ⊥ := ker_incBoundary_eq_bot h E hR2
  have hrange_le : LinearMap.range bd₂ ≤ LinearMap.ker bd₁ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    change (∑ e : E, if v.1 ∈ e.1 then ∑ t : F, if e.1 ⊆ t.1 then c t else 0 else 0) = 0
    have inner : ∀ e : E,
        (if v.1 ∈ e.1 then ∑ t : F, if e.1 ⊆ t.1 then c t else 0 else 0) =
        ∑ t : F, if v.1 ∈ e.1 ∧ e.1 ⊆ t.1 then c t else 0 := fun e ↦ by
      by_cases hve : v.1 ∈ e.1
      · simp [hve]
      · simp [hve]
    simp_rw [inner]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hvt : v.1 ∈ t.1
    · obtain ⟨e₁, e₂, hne_p, hfilt⟩ := hpair_vt t.1 t.2 v.1 hvt
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne_p]
      exact CharTwo.add_self_eq_zero (c t)
    · exact Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun ⟨hve, het⟩ ↦ hvt (het hve)
  obtain ⟨t_init, ht_init⟩ := h.nonempty
  obtain ⟨v₀, hv₀t⟩ := Finset.card_pos.mp (by
    rw [h.card_eq ht_init]
    omega)
  have hv₀V : v₀ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, t_init, ht_init, hv₀t⟩
  let u₀ : V := ⟨v₀, hv₀V⟩
  have hreach_range : ∀ z : Fin 7, Relation.ReflTransGen adj v₀ z → ∀ _ : z ∈ V,
      (fun u : V ↦ (if u.1 = z then (1 : ZMod 2) else 0) +
        (if u = u₀ then 1 else 0)) ∈ LinearMap.range bd₁ := by
    intro z hrz
    induction hrz with
    | refl =>
      intro _
      refine ⟨0, ?_⟩
      rw [map_zero]
      ext u
      simp only [Pi.zero_apply]
      have hu_iff : (u.1 = v₀) ↔ (u = u₀) := ⟨fun h1 ↦ Subtype.ext h1, congrArg Subtype.val⟩
      rw [if_congr hu_iff rfl rfl, CharTwo.add_self_eq_zero]
    | @tail x y _ hxy ih =>
      intro _
      let e_xy : E := ⟨{x, y}, hxy⟩
      have hstep : (fun u : V ↦ (if u.1 = y then (1 : ZMod 2) else 0) +
          (if u.1 = x then 1 else 0)) ∈ LinearMap.range bd₁ := by
        refine ⟨fun e : E ↦ if e = e_xy then 1 else 0, funext fun u ↦ ?_⟩
        change (∑ e : E, if u.1 ∈ e.1 then (if e = e_xy then (1 : ZMod 2) else 0) else 0) = _
        have heq_f : ∀ e : E,
            (if u.1 ∈ e.1 then (if e = e_xy then (1 : ZMod 2) else 0) else 0) =
            if e = e_xy then (if u.1 ∈ ({x, y} : Finset (Fin 7)) then 1 else 0) else 0 := fun e ↦ by
          by_cases he : e = e_xy
          · subst he
            simp [e_xy]
          · simp [he]
        simp_rw [heq_f, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hne_xy : x ≠ y := hadj_ne hxy
        by_cases hux : u.1 = x
        · simp [hux, hne_xy]
        · by_cases huy : u.1 = y
          · simp [huy, hne_xy.symm]
          · simp [hux, huy]
      have hadd := Submodule.add_mem _ hstep (ih (hEV {x, y} hxy x (by simp)))
      have hfun_eq :
          ((fun u : V ↦ (if u.1 = y then (1 : ZMod 2) else 0) + (if u.1 = x then 1 else 0)) +
            (fun u : V ↦ (if u.1 = x then (1 : ZMod 2) else 0) + (if u = u₀ then 1 else 0))) =
          (fun u : V ↦ (if u.1 = y then (1 : ZMod 2) else 0) + (if u = u₀ then 1 else 0)) :=
        funext fun u ↦ hchar2 _ _ _
      rwa [hfun_eq] at hadd
  let V' := {w : V // w ≠ u₀}
  let fam : V' → LinearMap.range bd₁ := fun w ↦
    ⟨fun u : V ↦ (if u.1 = w.1.1 then 1 else 0) + (if u = u₀ then 1 else 0),
      hreach_range w.1.1 (hconn v₀ hv₀V w.1.1 w.1.2) w.1.2⟩
  have hli : LinearIndependent (ZMod 2) fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    have hval := congrFun (congrArg Subtype.val hg) u.1
    rw [Submodule.coe_sum, Submodule.coe_zero, Finset.sum_apply, Pi.zero_apply] at hval
    have hterm : ∀ w : V', (g w • fam w).1 u.1 = if w = u then g u else 0 := fun w ↦ by
      change g w * ((if u.1.1 = w.1.1 then 1 else 0) + (if u.1 = u₀ then 1 else 0)) = _
      rw [ite_eq_right u.2, add_zero]
      by_cases hwu : w = u
      · subst hwu
        simp
      · rw [ite_eq_right (fun h1 ↦ hwu (Subtype.ext (Subtype.ext h1.symm))), mul_zero,
          ite_eq_right hwu]
    simp_rw [hterm] at hval
    simpa using hval
  have hcard_V' : Fintype.card V' = V.card - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
  have hrank_bd₁ : V.card - 1 ≤ Module.finrank (ZMod 2) (LinearMap.range bd₁) :=
    hcard_V' ▸ hli.fintype_card_le_finrank
  have hdim1 := LinearMap.finrank_range_add_finrank_ker bd₁
  rw [Module.finrank_pi, Fintype.card_coe] at hdim1
  have hdim2 := LinearMap.finrank_range_add_finrank_ker bd₂
  rw [hker₂, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_coe] at hdim2
  have hV_ge4 : 4 ≤ V.card :=
    (hcomp4 v₀ hv₀V).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hV_le7 : V.card ≤ 7 := (Finset.card_le_univ V).trans (by simp)
  have hFEV : F.card + V.card - 1 ≤ E.card := by
    have := Submodule.finrank_mono hrange_le
    omega
  let deg (e : Finset (Fin 7)) : ℕ := (F.filter (fun t ↦ e ⊆ t)).card
  let O : Finset (Finset (Fin 7)) := E.filter (fun e ↦ Odd (deg e))
  have hOne : O.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle Finset.Subset.rfl h.nonempty
    by_cases hρE : ρ ∈ E
    · exact Finset.notMem_empty ρ (hemp ▸ Finset.mem_filter.mpr ⟨hρE, hodd⟩)
    · obtain ⟨t₁, ht₁⟩ := Finset.nonempty_iff_ne_empty.mpr
        fun (h0 : (F.filter fun t ↦ ρ ⊆ t) = ∅) ↦ by
          rw [h0] at hodd
          exact Nat.not_odd_zero hodd
      exact hρE (hR2 t₁ (Finset.mem_filter.mp ht₁).1 ρ hρc (Finset.mem_filter.mp ht₁).2)
  have hO_even : ∀ v : Fin 7, Even (O.filter (fun e ↦ v ∈ e)).card := fun v ↦ by
    let Ev := E.filter (fun e ↦ v ∈ e)
    let Fv := F.filter (fun t ↦ v ∈ t)
    have hdeg_Ev : ∀ e ∈ Ev, deg e = (Fv.filter (fun t ↦ e ⊆ t)).card := fun e he ↦
      congrArg Finset.card (Finset.ext fun t ↦ by
        have hve : v ∈ e := (Finset.mem_filter.mp he).2
        simp only [Fv, Finset.mem_filter]
        exact ⟨fun ⟨ht, het⟩ ↦ ⟨⟨ht, het hve⟩, het⟩, fun ⟨⟨ht, _⟩, het⟩ ↦ ⟨ht, het⟩⟩)
    have hsum_deg : ∑ e ∈ Ev, deg e = 2 * Fv.card := by
      rw [Finset.sum_congr rfl hdeg_Ev, sum_card_filter_rel Ev Fv (fun e t ↦ e ⊆ t)]
      have ht2 : ∀ t ∈ Fv, (Ev.filter (fun e ↦ e ⊆ t)).card = 2 := fun t ht ↦ by
        obtain ⟨htF, hvt⟩ := Finset.mem_filter.mp ht
        obtain ⟨e₁, e₂, hne_p, hfilt⟩ := hpair_vt t htF v hvt
        have hbij : (Ev.filter (fun e ↦ e ⊆ t)).card =
            (Finset.univ.filter (fun e : E ↦ v ∈ e.1 ∧ e.1 ⊆ t)).card :=
          Finset.card_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1⟩)
            (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ _ _ h1 ↦ congrArg Subtype.val h1)
            (fun e he ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨e.2, (Finset.mem_filter.mp he).2.1⟩, (Finset.mem_filter.mp he).2.2⟩, rfl⟩)
        rw [hbij, hfilt, Finset.card_pair hne_p]
      rw [Finset.sum_congr rfl ht2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hfilt_eq : O.filter (fun e ↦ v ∈ e) = Ev.filter (fun e ↦ deg e % 2 = 1) := by
      ext e
      simp only [O, Ev, Finset.mem_filter, Nat.odd_iff]
      tauto
    have hcard_mod : (Ev.filter (fun e ↦ deg e % 2 = 1)).card = ∑ e ∈ Ev, deg e % 2 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one (deg e) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hfilt_eq, Nat.even_iff, hcard_mod, ← Finset.sum_nat_mod, hsum_deg]
    omega
  obtain ⟨e₀, he₀O⟩ := hOne
  have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀O).1
  obtain ⟨a, b, hab, he₀_eq⟩ := Finset.card_eq_two.mp (hE_card e₀ he₀E)
  have hex_other : ∀ {v : Fin 7} {e : Finset (Fin 7)}, e ∈ O → v ∈ e →
      ∃ e' ∈ O, v ∈ e' ∧ e' ≠ e := fun {v e} heO hve ↦ by
    by_contra hall_eq
    push Not at hall_eq
    have h1 : O.filter (fun d ↦ v ∈ d) = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨heO, hve⟩, fun d hd ↦
        hall_eq d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2⟩
    have hev := hO_even v
    rw [h1, Finset.card_singleton] at hev
    exact Nat.not_even_one hev
  obtain ⟨e₁, he₁O, ha_e₁, he₁_ne⟩ := hex_other he₀O (he₀_eq ▸ Finset.mem_insert_self a {b})
  have hc1_e₁ : (e₁.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha_e₁, hE_card e₁ (Finset.mem_filter.mp he₁O).1]
  obtain ⟨c, hc_e₁⟩ := Finset.card_eq_one.mp hc1_e₁
  have he₁_eq : e₁ = {a, c} := by rw [← Finset.insert_erase ha_e₁, hc_e₁]
  have hac : a ≠ c := (Finset.mem_erase.mp (hc_e₁ ▸ Finset.mem_singleton_self c)).1.symm
  have hbc : b ≠ c := fun h1 ↦ he₁_ne (he₁_eq.trans (h1 ▸ he₀_eq.symm))
  obtain ⟨e₂, he₂O, hc_e₂, he₂_ne1⟩ := hex_other he₁O
    (he₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have he₂_ne0 : e₂ ≠ e₀ := fun h1 ↦
    (Finset.mem_insert.mp (he₀_eq ▸ h1 ▸ hc_e₂)).elim hac.symm
      (fun h2 ↦ hbc (Finset.mem_singleton.mp h2).symm)
  have hO3_sub : ({e₀, e₁, e₂} : Finset (Finset (Fin 7))) ⊆ O := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₀O
    · exact (Finset.mem_insert.mp he').elim (fun h1 ↦ h1 ▸ he₁O)
        (fun h2 ↦ Finset.mem_singleton.mp h2 ▸ he₂O)
  have hO3_card : ({e₀, e₁, e₂} : Finset (Finset (Fin 7))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he₁_ne.symm, he₂_ne0.symm]),
      Finset.card_pair he₂_ne1.symm]
  have h3O : 3 ≤ O.card := hO3_card ▸ Finset.card_le_card hO3_sub
  have hdeg_lb : ∀ e ∈ E, (if e ∈ O then 3 else 2) ≤ deg e := fun e he ↦ by
    obtain ⟨_, t₀, ht₀, het₀⟩ := Finset.mem_filter.mp he
    have hc_sd : (t₀ \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset het₀, h.card_eq ht₀, hE_card e he]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc_sd
    obtain ⟨hxt₀, _⟩ := Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)
    have her_eq : t₀.erase x = e := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by
        by_contra hye
        exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp
          (hx_eq ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, hye⟩)))
      (by rw [hE_card e he, Finset.card_erase_of_mem hxt₀, h.card_eq ht₀])
    obtain ⟨t₁, ht₁, ht₁ne, hsub₁⟩ := h.ridge_two ht₀ hxt₀
    have h2 : 2 ≤ deg e := (Finset.card_pair ht₁ne.symm) ▸ Finset.card_le_card (fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨ht₀, het₀⟩
      · exact Finset.mem_singleton.mp ht' ▸ Finset.mem_filter.mpr ⟨ht₁, her_eq ▸ hsub₁⟩)
    by_cases heO : e ∈ O
    · rw [ite_eq_left heO]
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp heO).2
      omega
    · rw [ite_eq_right heO]
      exact h2
  have hsum_3F : ∑ e ∈ E, deg e = 3 * F.card := by
    rw [sum_card_filter_rel E F (fun e t ↦ e ⊆ t)]
    have ht3 : ∀ t ∈ F, (E.filter (fun e ↦ e ⊆ t)).card = 3 := fun t ht ↦ by
      have heq_f : E.filter (fun e ↦ e ⊆ t) = t.powersetCard 2 := Finset.ext fun e ↦
        ⟨fun h1 ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp h1).2,
            hE_card e (Finset.mem_filter.mp h1).1⟩,
         fun h1 ↦ Finset.mem_filter.mpr ⟨hR2 t ht e (Finset.mem_powersetCard.mp h1).2
            (Finset.mem_powersetCard.mp h1).1, (Finset.mem_powersetCard.mp h1).1⟩⟩
      rw [heq_f, Finset.card_powersetCard, h.card_eq ht]
      rfl
    rw [Finset.sum_congr rfl ht3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_lb : ∑ e ∈ E, (if e ∈ O then 3 else 2) = 2 * E.card + O.card := by
    have hsplit : ∀ e ∈ E, (if e ∈ O then 3 else 2) = 2 + (if e ∈ O then 1 else 0) := fun e _ ↦ by
      by_cases heO : e ∈ O
      · simp [heO]
      · simp [heO]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_comm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      show E.filter (fun e ↦ e ∈ O) = O from Finset.ext fun e ↦
        ⟨fun h1 ↦ (Finset.mem_filter.mp h1).2,
          fun h1 ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h1⟩⟩]
  have hineq_2EO : 2 * E.card + O.card ≤ 3 * F.card :=
    hsum_lb ▸ hsum_3F ▸ Finset.sum_le_sum hdeg_lb
  have h_exact : V.card = 7 ∧ E.card = 21 ∧ O.card = 3 ∧ F.card = 15 := by
    rcases (show V.card = 4 ∨ V.card = 5 ∨ V.card = 6 ∨ V.card = 7 by omega) with
      h4 | h5 | h6 | h7
    · have hc : V.card.choose 2 = 6 := by
        rw [h4]
        rfl
      omega
    · have hc : V.card.choose 2 = 10 := by
        rw [h5]
        rfl
      omega
    · have hc : V.card.choose 2 = 15 := by
        rw [h6]
        rfl
      omega
    · have hc : V.card.choose 2 = 21 := by
        rw [h7]
        rfl
      omega
  obtain ⟨_, hE21, hO3, hF15⟩ := h_exact
  have hdeg_eq : ∀ e ∈ E, deg e = if e ∈ O then 3 else 2 :=
    fun e he ↦ ((Finset.sum_eq_sum_iff_of_le hdeg_lb).mp (by omega) e he).symm
  have hE_all : E = Finset.univ.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hE21 ▸ le_rfl)
  have hO_eq3 : O = {e₀, e₁, e₂} :=
    (Finset.eq_of_subset_of_card_le hO3_sub (by rw [hO3, hO3_card])).symm
  obtain ⟨e_b, hebO, hb_eb, heb_ne0⟩ := hex_other he₀O
    (he₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hb_in_e₂ : b ∈ e₂ := by
    rw [hO_eq3] at hebO
    rcases Finset.mem_insert.mp hebO with heq0 | heb'
    · exact False.elim (heb_ne0 heq0)
    · rcases Finset.mem_insert.mp heb' with heq1 | heb''
      · rw [heq1, he₁_eq, Finset.mem_insert, Finset.mem_singleton] at hb_eb
        exact False.elim (hb_eb.elim (fun h1 ↦ hab h1.symm) hbc)
      · exact Finset.mem_singleton.mp heb'' ▸ hb_eb
  have he₂_eq : e₂ = {b, c} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hb_in_e₂ (Finset.singleton_subset_iff.mpr hc_e₂))
    (by rw [hE_card e₂ (Finset.mem_filter.mp he₂O).1, Finset.card_pair hbc])).symm
  have hO_tri : O = {{a, b}, {a, c}, {b, c}} := by rw [hO_eq3, he₀_eq, he₁_eq, he₂_eq]
  obtain ⟨π, hπa, hπb, hπc⟩ := exists_perm_three hab hac hbc
  refine not_isBlockedTopFamily_two_std (h.map_equiv π)
    ((Finset.card_image_of_injective F (Finset.image_injective π.injective)).trans hF15)
    (fun e heE ↦ ?_)
  have he_pre : e.image π.symm ∈ E := hE_all ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    (Finset.card_image_of_injective e π.symm.injective).trans (Finset.mem_powersetCard.mp heE).2⟩
  have hbij : ((F.image (fun t ↦ t.image π)).filter (fun t' ↦ e ⊆ t')).card =
      deg (e.image π.symm) :=
    Finset.card_bij (fun t' _ ↦ t'.image π.symm)
      (fun t' ht' ↦ by
        obtain ⟨ht'F, het'⟩ := Finset.mem_filter.mp ht'
        obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp ht'F
        rw [image_symm_image]
        exact Finset.mem_filter.mpr ⟨htF, (subset_image_symm_iff π.symm).mp het'⟩)
      (fun _ _ _ _ h1 ↦ (Finset.image_inj π.symm.injective).mp h1)
      (fun t ht ↦ ⟨t.image π, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1,
          (subset_image_symm_iff π.symm).mpr (Finset.mem_filter.mp ht).2⟩, image_symm_image π t⟩)
  have hO_img : O.image (fun d ↦ d.image π) = {{0, 1}, {0, 2}, {1, 2}} := by
    rw [hO_tri]
    simp [hπa, hπb, hπc]
  have hO_iff : e.image π.symm ∈ O ↔ e ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))) :=
    ⟨fun hm ↦ by
      have h1 := Finset.mem_image_of_mem (fun d : Finset (Fin 7) ↦ d.image π) hm
      change (e.image π.symm).image π.symm.symm ∈ O.image (fun d ↦ d.image π) at h1
      rwa [image_symm_image, hO_img] at h1,
     fun hm ↦ by
      rw [← hO_img] at hm
      obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hm
      rwa [image_symm_image]⟩
  rw [hbij, hdeg_eq _ he_pre, if_congr hO_iff rfl rfl]

/-- Concrete `3`-edge cycle `{{0, 1}, {0, 2}, {1, 2}} = ({0, 1, 2}).powersetCard 2` on `Fin 7`,
having degree `2` at each active vertex `{0, 1, 2}` yet forming a `\mathbb{Z}_2` `1`-cycle. -/
def sevenTriangleCycle : Finset (Finset (Fin 7)) :=
  ({0, 1, 2} : Finset (Fin 7)).powersetCard 2

/-- `sevenTriangleCycle` consists of `3` edges. -/
@[simp]
theorem card_sevenTriangleCycle : sevenTriangleCycle.card = 3 := by decide

/-- Benchmark witness: `sevenTriangleCycle` is not a blocked `1`-dimensional family on `Fin 7`. -/
theorem not_isBlockedTopFamily_one_sevenTriangleCycle :
    ¬ IsBlockedTopFamily 1 sevenTriangleCycle :=
  not_isBlockedTopFamily_one

end PreAbstractSimplicialComplex

end
