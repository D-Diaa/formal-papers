module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Ma–Qiu Exact Clique-Count Extremal Theorem

This module proves the Ma–Qiu generalized Turán theorem
(`SimpleGraph.exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical`) determining
`ex(n, K_m, H)` and its unique extremal graph `turanGraph n (k - 1)` for every finite edge-critical
graph `H` with `χ(H) = k > m ≥ 2`, together with concrete specializations on `K_3` and `K_4`.

## Main declarations

- `SimpleGraph.exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical`
- `SimpleGraph.isEdgeCritical_top_fin_four`
- `SimpleGraph.generalizedExtremalNumber_top_fin_two_top_fin_three_eventually`
- `SimpleGraph.generalizedExtremalNumber_top_fin_three_top_fin_four_eventually`

## References

- J. Ma and Y. Qiu, *Some sharp results on the generalized Turán numbers*, European J. Combin.
  **84** (2020), 103026.
-/

public section

namespace SimpleGraph

open Finset
/-! ### 3. The Ma–Qiu Exact Clique-Count Extremal Theorem -/

section MaQiuEdgeCritical

private lemma card_filter_notMem_add_mem {α : Type*} [DecidableEq α]
    (s : Finset (Finset α)) (x : α) :
    (s.filter (fun K ↦ x ∉ K)).card + (s.filter (fun K ↦ x ∈ K)).card = s.card := by
  simpa only [add_comm] using Finset.card_filter_add_card_filter_not (fun K ↦ x ∈ K) (s := s)

private lemma map_subtype_eq {α : Type*} (S : Finset α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x ∈ S, p x) :
    (S.subtype p).map (Function.Embedding.subtype p) = S := by
  ext y; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hp y hy, hy⟩⟩

private lemma card_cliqueFinset_induce_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (m : ℕ)
    [DecidableRel (G.induce ({x}ᶜ : Set V)).Adj] :
    ((G.cliqueFinset m).filter (fun K ↦ x ∉ K)).card =
      ((G.induce ({x}ᶜ : Set V)).cliqueFinset m).card := by
  refine card_nbij' (fun K ↦ K.subtype (· ∈ ({x}ᶜ : Set V)))
    (fun K' ↦ K'.map (Function.Embedding.subtype _))
    (fun K hK ↦ ?_) (fun K' hK' ↦ ?_)
    (fun K hK ↦ map_subtype_eq K _ fun y hy h ↦ by subst h; exact (mem_filter.mp hK).2 hy)
    (fun K' _ ↦ by ext ⟨y, hy⟩; simp only [mem_subtype, mem_map, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hy, h⟩⟩)
  · rcases mem_filter.mp hK with ⟨hKm, hnx⟩
    rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_induce_iff,
      map_subtype_eq K _ fun y hy h ↦ by subst h; exact hnx hy]
    exact mem_cliqueFinset_iff.mp hKm
  · rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_induce_iff] at hK'
    rw [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff]; exact ⟨hK', by simp⟩

private lemma card_cliqueFinset_induce_compl_add_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (r : ℕ)
    [DecidableRel (G.induce ({x}ᶜ : Set V)).Adj]
    [DecidableRel (G.induce (G.neighborSet x)).Adj] :
    (G.cliqueFinset (r + 1)).card ≤ ((G.induce ({x}ᶜ : Set V)).cliqueFinset (r + 1)).card +
      ((G.induce (G.neighborSet x)).cliqueFinset r).card := by
  have hC1 : ((G.cliqueFinset (r + 1)).filter (fun K ↦ x ∈ K)).card ≤
      ((G.induce (G.neighborSet x)).cliqueFinset r).card := by
    have hsub_nbr {K : Finset V} (hK : K ∈ (G.cliqueFinset (r + 1)).filter (fun K ↦ x ∈ K))
        {y : V} (hy : y ∈ K.erase x) : y ∈ G.neighborSet x :=
      (G.isNClique_iff.mp (mem_cliqueFinset_iff.mp (mem_filter.mp hK).1)).1
        (mem_filter.mp hK).2 (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    refine card_le_card_of_injOn (fun K ↦ (K.erase x).subtype (· ∈ G.neighborSet x))
      (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ hEq ↦ ?_)
    · rcases mem_filter.mp hK with ⟨hKm, hxK⟩
      rcases G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm) with ⟨hcl, hcard⟩
      rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_induce_iff, G.isNClique_iff,
        map_subtype_eq _ (· ∈ G.neighborSet x) fun _ hy ↦ hsub_nbr hK hy]
      exact ⟨hcl.subset (erase_subset _ _), by rw [card_erase_of_mem hxK, hcard]; omega⟩
    · have herase_eq : K₁.erase x = K₂.erase x :=
        (map_subtype_eq (K₁.erase x) (· ∈ G.neighborSet x) fun _ hy ↦ hsub_nbr hK₁ hy).symm.trans
          ((congrArg (Finset.map (Function.Embedding.subtype _)) hEq).trans
            (map_subtype_eq (K₂.erase x) (· ∈ G.neighborSet x) fun _ hy ↦ hsub_nbr hK₂ hy))
      rw [← insert_erase (mem_filter.mp hK₁).2, ← insert_erase (mem_filter.mp hK₂).2, herase_eq]
  rw [← card_filter_notMem_add_mem (G.cliqueFinset (r + 1)) x,
    card_cliqueFinset_induce_compl_eq G x (r + 1)]; omega

private lemma card_cliqueFinset_turanGraph_succ_sub_ge (s' ℓ r : ℕ) (hℓ : 1 ≤ ℓ)
    (_hr : r ≤ ℓ - 1) :
    ((ℓ - 1).choose r) * (s' / ℓ) ^ r ≤ ((turanGraph (s' + 1) ℓ).cliqueFinset (r + 1)).card -
      ((turanGraph s' ℓ).cliqueFinset (r + 1)).card := by
  classical
  let T := turanGraph (s' + 1) ℓ; let x : Fin (s' + 1) := Fin.last s'
  let C0 := (T.cliqueFinset (r + 1)).filter (fun K ↦ x ∉ K)
  let C1 := (T.cliqueFinset (r + 1)).filter (fun K ↦ x ∈ K)
  have hiso : T.induce ({x}ᶜ : Set (Fin (s' + 1))) ≃g turanGraph s' ℓ :=
    { toFun := fun v ↦
        ⟨v.1.1, by have h := v.1.2; have : v.1.1 ≠ s' := fun e ↦ v.2 (Fin.ext e); omega⟩
      invFun := fun v ↦ ⟨v.castSucc, fun h ↦ by have := congrArg Fin.val h; simp [x] at this; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by simp [T, turanGraph_adj] }
  have hC0 : C0.card = ((turanGraph s' ℓ).cliqueFinset (r + 1)).card := by
    rw [card_cliqueFinset_induce_compl_eq T x (r + 1), ← copyCount_top_eq_card_cliqueFinset,
      copyCount_iso_congr hiso (RelIso.refl _), copyCount_top_eq_card_cliqueFinset]
  let c0 : Fin ℓ := ⟨s' % ℓ, Nat.mod_lt s' (by omega)⟩; let U : Finset (Fin ℓ) := univ.erase c0
  let Dom := U.powersetCard r × (Fin r → Fin (s' / ℓ))
  let ord (d : Dom) : Fin r ≃o d.1.1 := d.1.1.orderIsoOfFin (mem_powersetCard.mp d.1.2).2
  let vtx (d : Dom) (k : Fin r) : Fin (s' + 1) :=
    ⟨(d.2 k).1 * ℓ + (ord d k).1.1, by
      have hq1 : ((d.2 k).1 + 1) * ℓ ≤ s' :=
        (Nat.mul_le_mul_right ℓ (d.2 k).2).trans (Nat.div_mul_le_self s' ℓ)
      have hq2 : (d.2 k).1 * ℓ + ℓ ≤ s' := by linarith
      have := (ord d k).1.2; omega⟩
  have hvtx_mod (d : Dom) (k : Fin r) : (vtx d k).1 % ℓ = (ord d k).1.1 := by
    dsimp only [vtx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ord d k).1.2]
  have hvtx_div (d : Dom) (k : Fin r) : (vtx d k).1 / ℓ = (d.2 k).1 := by
    dsimp only [vtx]; rw [Nat.mul_comm _ ℓ, Nat.mul_add_div (by omega : 0 < ℓ),
      Nat.div_eq_of_lt (ord d k).1.2, add_zero]
  have hvtx_inj (d : Dom) : Function.Injective (vtx d) := fun k₁ k₂ h ↦
    (ord d).injective <| Subtype.ext <| Fin.ext <|
      (hvtx_mod d k₁).symm.trans ((congrArg (·.1 % ℓ) h).trans (hvtx_mod d k₂))
  have hvtx_ne_c0 (d : Dom) (k : Fin r) : (vtx d k).1 % ℓ ≠ s' % ℓ := fun h ↦
    (ne_of_mem_erase ((mem_powersetCard.mp d.1.2).1 (ord d k).2))
      (Fin.ext ((hvtx_mod d k).symm.trans h))
  have hvtx_ne_x (d : Dom) (k : Fin r) : vtx d k ≠ x :=
    fun h ↦ hvtx_ne_c0 d k (by simpa [x] using congrArg (·.1 % ℓ) h)
  have hDom_le_C1 : ((ℓ - 1).choose r) * (s' / ℓ) ^ r ≤ C1.card := by
    have hcard_dom : Fintype.card Dom = ((ℓ - 1).choose r) * (s' / ℓ) ^ r := by
      rw [Fintype.card_prod, Fintype.card_coe, card_powersetCard,
        card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [← hcard_dom, ← card_univ]
    refine card_le_card_of_injOn (fun d ↦ insert x (univ.image (vtx d)))
      (fun d _ ↦ ?_) (fun d₁ _ d₂ _ hEq ↦ ?_)
    · have hx_not : x ∉ univ.image (vtx d) := by
        simp only [mem_image, mem_univ, true_and, not_exists]; exact hvtx_ne_x d
      dsimp only; rw [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff, T.isNClique_iff]
      refine ⟨⟨fun a ha b hb hab ↦ ?_, by rw [card_insert_of_notMem hx_not,
        card_image_of_injective _ (hvtx_inj d), card_univ, Fintype.card_fin]⟩, mem_insert_self x _⟩
      rw [Finset.mem_coe, mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · rcases mem_image.mp hb with ⟨k, -, rfl⟩; simp [T, turanGraph_adj, x, (hvtx_ne_c0 d k).symm]
      · rcases mem_image.mp ha with ⟨k, -, rfl⟩; simp [T, turanGraph_adj, x, hvtx_ne_c0 d k]
      · rcases mem_image.mp ha with ⟨k₁, -, rfl⟩; rcases mem_image.mp hb with ⟨k₂, -, rfl⟩
        simp only [T, turanGraph_adj, hvtx_mod]
        exact fun h ↦ hab (congrArg (vtx d) ((ord d).injective (Subtype.ext (Fin.ext h))))
    · have herase_eq : univ.image (vtx d₁) = univ.image (vtx d₂) := by
        have h1 := congrArg (fun S : Finset (Fin (s' + 1)) ↦ S.erase x) hEq
        rwa [erase_insert (by simp [hvtx_ne_x d₁]), erase_insert (by simp [hvtx_ne_x d₂])] at h1
      have hsub_I (a b : Dom) (himg : univ.image (vtx a) = univ.image (vtx b)) : a.1.1 ⊆ b.1.1 := by
        intro c hc; rcases mem_image.mp (himg ▸ mem_image.mpr
          ⟨(ord a).symm ⟨c, hc⟩, mem_univ _, rfl⟩) with ⟨k₂, -, hk₂⟩
        have hc2 : (ord b k₂).1 = c := by ext; rw [← hvtx_mod b k₂, hk₂, hvtx_mod a]; simp
        exact hc2 ▸ (ord b k₂).2
      have hI_eq : d₁.1.1 = d₂.1.1 :=
        le_antisymm (hsub_I d₁ d₂ herase_eq) (hsub_I d₂ d₁ herase_eq.symm)
      rcases d₁ with ⟨⟨I₁, hI₁⟩, q₁⟩; rcases d₂ with ⟨⟨I₂, hI₂⟩, q₂⟩
      dsimp only at hI_eq; subst hI_eq; congr 1; funext k; apply Fin.ext
      rcases mem_image.mp (herase_eq ▸ mem_image.mpr ⟨k, mem_univ k, rfl⟩) with ⟨j, -, hj⟩
      have hjk : j = k := (ord ⟨⟨I₁, hI₂⟩, q₂⟩).injective <| Subtype.ext <| Fin.ext <|
        (hvtx_mod ⟨⟨I₁, hI₂⟩, q₂⟩ j).symm.trans
          ((congrArg (·.1 % ℓ) hj).trans (hvtx_mod ⟨⟨I₁, hI₁⟩, q₁⟩ k))
      subst hjk; rw [← hvtx_div ⟨⟨I₁, hI₂⟩, q₂⟩ j, hj, hvtx_div]
  have hsplit := (card_filter_notMem_add_mem (T.cliqueFinset (r + 1)) x).symm
  dsimp only [T, C0, C1] at hC0 hDom_le_C1 hsplit; omega

private lemma card_cliqueFinset_turanGraph_le_choose_mul_pow (d p r : ℕ) (hp : 1 ≤ p) :
    ((turanGraph d p).cliqueFinset r).card ≤ (p.choose r) * (d / p + 1) ^ r := by
  classical
  let proj : Finset (Fin d) → Finset (Fin p) := fun K ↦
    K.image fun v ↦ ⟨v.1 % p, Nat.mod_lt v.1 hp⟩
  have hproj_mem {K : Finset (Fin d)} (hK : K ∈ (turanGraph d p).cliqueFinset r) :
      proj K ∈ (univ : Finset (Fin p)).powersetCard r := by
    rcases (turanGraph d p).isNClique_iff.mp (mem_cliqueFinset_iff.mp hK) with ⟨hcl, hcard⟩
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [← hcard]
    refine card_image_of_injOn fun u hu v hv heq ↦ ?_
    by_contra huv
    have hadj := hcl hu hv huv
    rw [turanGraph_adj] at hadj
    exact hadj (congrArg Fin.val heq)
  rw [Finset.card_eq_sum_card_fiberwise (f := proj)
    (t := (univ : Finset (Fin p)).powersetCard r) (fun _ hK ↦ hproj_mem hK)]
  calc ∑ I ∈ (univ : Finset (Fin p)).powersetCard r,
        ((turanGraph d p).cliqueFinset r |>.filter fun K ↦ proj K = I).card
      ≤ ∑ _I ∈ (univ : Finset (Fin p)).powersetCard r, (d / p + 1) ^ r := by
        refine sum_le_sum fun I hI ↦ ?_
        have hIcard : I.card = r := (mem_powersetCard.mp hI).2
        let ord : Fin r ≃o I := I.orderIsoOfFin hIcard
        let enc : Finset (Fin d) → (Fin r → Fin (d / p + 1)) := fun K k ↦
          let i : Fin p := (ord k).1
          let S := K.filter fun v : Fin d ↦ v.1 % p = i.1
          if h : S.Nonempty then
            ⟨h.choose.1 / p, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt h.choose.2))⟩
          else ⟨0, Nat.succ_pos _⟩
        have henc_inj : Set.InjOn enc
            ↑((turanGraph d p).cliqueFinset r |>.filter fun K ↦ proj K = I) := by
          intro K₁ hK₁ K₂ hK₂ heq
          obtain ⟨hKm₁, hpr₁⟩ := mem_filter.mp (Finset.mem_coe.mp hK₁)
          obtain ⟨hKm₂, hpr₂⟩ := mem_filter.mp (Finset.mem_coe.mp hK₂)
          rcases (turanGraph d p).isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm₁) with ⟨hcl₁, _⟩
          rcases (turanGraph d p).isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm₂) with ⟨hcl₂, _⟩
          have hsub_eq : ∀ (K : Finset (Fin d)), (turanGraph d p).IsClique ↑K → proj K = I →
              ∀ k : Fin r, ∃! v ∈ K, v.1 % p = (ord k).1.1 := by
            intro K hclK hprK k
            have hiI : (ord k).1 ∈ proj K := hprK ▸ (ord k).2
            rcases mem_image.mp hiI with ⟨v, hvK, hvi⟩
            refine ⟨v, ⟨hvK, congrArg Fin.val hvi⟩, fun w ⟨hwK, hwmod⟩ ↦ ?_⟩
            by_contra hwv
            have hadj := hclK hwK hvK hwv
            rw [turanGraph_adj] at hadj
            exact hadj (hwmod.trans (congrArg Fin.val hvi).symm)
          have huniq : ∀ k : Fin r, {v ∈ K₁ | v.1 % p = (ord k).1.1} =
              {v ∈ K₂ | v.1 % p = (ord k).1.1} := fun k ↦ by
            obtain ⟨v₁, ⟨hv₁K, hv₁m⟩, hu₁⟩ := hsub_eq K₁ hcl₁ hpr₁ k
            obtain ⟨v₂, ⟨hv₂K, hv₂m⟩, hu₂⟩ := hsub_eq K₂ hcl₂ hpr₂ k
            have hne₁ : {v ∈ K₁ | v.1 % p = (ord k).1.1}.Nonempty :=
              ⟨v₁, mem_filter.mpr ⟨hv₁K, hv₁m⟩⟩
            have hne₂ : {v ∈ K₂ | v.1 % p = (ord k).1.1}.Nonempty :=
              ⟨v₂, mem_filter.mpr ⟨hv₂K, hv₂m⟩⟩
            have hc₁ := mem_filter.mp (hne₁.choose_spec)
            have hc₂ := mem_filter.mp (hne₂.choose_spec)
            have hdiv : hne₁.choose.1 / p = hne₂.choose.1 / p := by
              have hk := congrFun heq k
              dsimp only [enc] at hk
              simp only [hne₁, hne₂, ↓reduceDIte] at hk
              exact congrArg Fin.val hk
            have hv12 : hne₁.choose = hne₂.choose := Fin.ext <| by
              rw [← Nat.div_add_mod hne₁.choose.1 p, ← Nat.div_add_mod hne₂.choose.1 p,
                hdiv, hc₁.2, hc₂.2]
            have hS₁ : {v ∈ K₁ | v.1 % p = (ord k).1.1} = {hne₁.choose} := by
              ext w; simp only [mem_filter, mem_singleton]
              exact ⟨fun hw ↦ (hu₁ w hw).trans (hu₁ _ hc₁).symm, fun h ↦ h ▸ hc₁⟩
            have hS₂ : {v ∈ K₂ | v.1 % p = (ord k).1.1} = {hne₂.choose} := by
              ext w; simp only [mem_filter, mem_singleton]
              exact ⟨fun hw ↦ (hu₂ w hw).trans (hu₂ _ hc₂).symm, fun h ↦ h ▸ hc₂⟩
            rw [hS₁, hS₂, hv12]
          ext w
          refine ⟨fun hw₁ ↦ ?_, fun hw₂ ↦ ?_⟩
          · have hwi : (⟨w.1 % p, Nat.mod_lt w.1 hp⟩ : Fin p) ∈ I :=
              hpr₁ ▸ mem_image.mpr ⟨w, hw₁, rfl⟩
            let k := ord.symm ⟨⟨w.1 % p, Nat.mod_lt w.1 hp⟩, hwi⟩
            have hwk : w.1 % p = (ord k).1.1 := by
              have := congrArg (fun x : I ↦ x.1.1) (ord.apply_symm_apply ⟨_, hwi⟩)
              exact this.symm
            have hwS : w ∈ {v ∈ K₁ | v.1 % p = (ord k).1.1} := mem_filter.mpr ⟨hw₁, hwk⟩
            rw [huniq k] at hwS
            exact (mem_filter.mp hwS).1
          · have hwi : (⟨w.1 % p, Nat.mod_lt w.1 hp⟩ : Fin p) ∈ I :=
              hpr₂ ▸ mem_image.mpr ⟨w, hw₂, rfl⟩
            let k := ord.symm ⟨⟨w.1 % p, Nat.mod_lt w.1 hp⟩, hwi⟩
            have hwk : w.1 % p = (ord k).1.1 := by
              have := congrArg (fun x : I ↦ x.1.1) (ord.apply_symm_apply ⟨_, hwi⟩)
              exact this.symm
            have hwS : w ∈ {v ∈ K₂ | v.1 % p = (ord k).1.1} := mem_filter.mpr ⟨hw₂, hwk⟩
            rw [← huniq k] at hwS
            exact (mem_filter.mp hwS).1
        calc ((turanGraph d p).cliqueFinset r |>.filter fun K ↦ proj K = I).card
            ≤ Fintype.card (Fin r → Fin (d / p + 1)) := by
              rw [← card_univ]
              exact card_le_card_of_injOn enc (fun _ _ ↦ mem_univ _) henc_inj
          _ = (d / p + 1) ^ r := by simp
    _ = (p.choose r) * (d / p + 1) ^ r := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_cliqueFinset_deleteEdges_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (s : Set (Sym2 V))).Adj] (r : ℕ) (hr : 2 ≤ r) :
    (G.cliqueFinset r).card ≤ ((G.deleteEdges (s : Set (Sym2 V))).cliqueFinset r).card +
      s.card * (Fintype.card V) ^ (r - 2) := by
  let G' := G.deleteEdges (s : Set (Sym2 V))
  let Lost := G.cliqueFinset r \ G'.cliqueFinset r
  let fib (e : Sym2 V) : Finset (Finset V) :=
    Sym2.lift ⟨fun u v ↦ if u = v then ∅ else
      (G.cliqueFinset r).filter (fun K ↦ u ∈ K ∧ v ∈ K), fun u v ↦ by
        by_cases h : u = v <;> simp [h, eq_comm, and_comm]⟩ e
  have hLost_sub : Lost ⊆ s.biUnion fib := by
    intro K hK; rcases mem_sdiff.mp hK with ⟨hKG, hnKG'⟩
    rcases G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hKG) with ⟨hcl, hcard⟩
    have hnot_cl : ¬ G'.IsClique K := fun h ↦ hnKG' (mem_cliqueFinset_iff.mpr ⟨h, hcard⟩)
    rw [isClique_iff, Set.Pairwise] at hnot_cl; push Not at hnot_cl
    rcases hnot_cl with ⟨u, hu, v, hv, huv, hnot_adj⟩
    simp only [G', deleteEdges_adj, Finset.mem_coe, not_and, not_not] at hnot_adj
    exact mem_biUnion.mpr ⟨s(u, v), hnot_adj (hcl hu hv huv), by
      simp [fib, Sym2.lift_mk, huv, hKG, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv]⟩
  have hfiber (e : Sym2 V) : (fib e).card ≤ (Fintype.card V) ^ (r - 2) := by
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv; simp [fib]
      · simp only [fib, Sym2.lift_mk, huv, ↓reduceIte]
        have hle_powset : ((G.cliqueFinset r).filter (fun K ↦ u ∈ K ∧ v ∈ K)).card ≤
            ((univ : Finset V).powersetCard (r - 2)).card := by
          refine card_le_card_of_injOn (fun K ↦ (K.erase u).erase v) (fun K hK ↦ ?_)
            (fun K₁ hK₁ K₂ hK₂ hEq ↦ ?_)
          · rcases mem_filter.mp hK with ⟨hKm, hu, hv⟩
            have hv' : v ∈ K.erase u := mem_erase.mpr ⟨Ne.symm huv, hv⟩
            rw [Finset.mem_coe, mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
            rw [card_erase_of_mem hv', card_erase_of_mem hu, (mem_cliqueFinset_iff.mp hKm).2]; omega
          · have hins {K : Finset V} (hz : u ∈ K ∧ v ∈ K) :
                insert u (insert v ((K.erase u).erase v)) = K := by
              rw [insert_erase (mem_erase.mpr ⟨Ne.symm huv, hz.2⟩), insert_erase hz.1]
            have h1 := congrArg (fun S : Finset V ↦ insert u (insert v S)) hEq; dsimp only at h1
            rwa [hins (mem_filter.mp hK₁).2, hins (mem_filter.mp hK₂).2] at h1
        rw [card_powersetCard, card_univ] at hle_powset
        exact hle_powset.trans (Nat.choose_le_pow (Fintype.card V) (r - 2))
  exact (card_le_card fun K hK ↦ if h : K ∈ G'.cliqueFinset r then mem_union_left _ h
    else mem_union_right _ (mem_sdiff.mpr ⟨hK, h⟩)).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left (((card_le_card hLost_sub).trans card_biUnion_le).trans
      ((sum_le_sum fun e _ ↦ hfiber e).trans_eq (by rw [sum_const, smul_eq_mul]))) _

private def cliqueHypergraphLocal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : TauCeti.UniformHypergraph r V where
  edges := G.cliqueFinset r
  edge_card _ he := (mem_cliqueFinset_iff.mp he).2

private lemma rpow_inv_le_of_pow_le_local {M n k : ℕ} (hk : 1 ≤ k) (h : M ^ k ≤ n) :
    (M : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr : (M : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h
  rw [← Real.rpow_natCast (M : ℝ) k] at hr
  have h1 := Real.rpow_le_rpow (by positivity) hr (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1

private lemma card_cliqueFinset_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 1).card = Fintype.card V := by
  rw [← card_univ]; refine (card_nbij singleton (fun v _ ↦ by simp [cliqueFinset, isNClique_one])
    (fun _ _ _ _ h ↦ singleton_injective h) (fun s hs ↦ ?_)).symm
  obtain ⟨v, rfl⟩ := isNClique_one.mp (mem_cliqueFinset_iff.mp hs); exact ⟨v, mem_univ v, rfl⟩

private lemma exists_card_cliqueFinset_le_of_colorable_free.{u, w}
    {U : Type w} [Finite U] (F : SimpleGraph U) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hcol : F.Colorable ℓ) (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ D₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], D₀ ≤ Fintype.card V → F.Free J →
      ((J.cliqueFinset r).card : ℝ) ≤
        ((turanGraph (Fintype.card V) (ℓ - 1)).cliqueFinset r).card +
          η * (Fintype.card V : ℝ) ^ r := by
  classical
  have := Fintype.ofFinite U; rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨0, fun {V} _ _ J _ _ _ ↦ ?_⟩
    rw [card_cliqueFinset_one J, card_cliqueFinset_one, Fintype.card_fin]
    exact le_add_of_nonneg_right (mul_nonneg hη.le (pow_nonneg (Nat.cast_nonneg _) _))
  · obtain ⟨CF⟩ := hcol; let m : ℕ := max 1 (Fintype.card U); have hm : 1 ≤ m := le_max_left 1 _
    have hF_in_K : F ⊑ completeEquipartiteGraph ℓ m := by
      let S (i : Fin ℓ) : Finset U := univ.filter (fun u ↦ CF u = i)
      have hEmb (i : Fin ℓ) : Nonempty (S i ↪ Fin m) := by
        rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe, Fintype.card_fin]
        exact (card_filter_le _ _).trans ((card_univ (α := U)).symm ▸ le_max_right 1 _)
      let φ (i : Fin ℓ) : S i ↪ Fin m := Classical.arbitrary _
      refine ⟨⟨⟨fun u ↦ (CF u, φ (CF u) ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩),
        fun hab ↦ CF.valid hab⟩, fun x₁ x₂ hEq ↦ ?_⟩⟩
      have hfst : CF x₁ = CF x₂ := congrArg Prod.fst hEq
      have harg (j : Fin ℓ) (hj : CF x₁ = j) : φ j ⟨x₁, mem_filter.mpr ⟨mem_univ x₁, hj⟩⟩ =
          φ (CF x₁) ⟨x₁, mem_filter.mpr ⟨mem_univ x₁, rfl⟩⟩ := by subst hj; rfl
      exact congrArg Subtype.val
        ((φ (CF x₂)).injective ((harg _ hfst).trans (congrArg Prod.snd hEq)))
    obtain ⟨C, _, hHT⟩ :=
      TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
        ℓ hℓ (fun _ ↦ m) (fun _ ↦ hm)
    obtain ⟨δ_rem, hδ_rem_pos, hrem⟩ := graph_removal.{u, 0} (⊤ : SimpleGraph (Fin ℓ))
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ hη
    obtain ⟨M, hM⟩ := exists_nat_ge ((ℓ.factorial : ℝ) * C / δ_rem)
    refine ⟨max 1 (M ^ (m ^ (ℓ - 1))), fun {V} _ _ J _ hd hfree ↦ ?_⟩; set d := Fintype.card V
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (le_max_left 1 _).trans hd
    have hH_free : ¬ (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin ℓ ↦ m)).Embeds
        (cliqueHypergraphLocal J ℓ) := by
      intro hemb; rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff] at hemb
      rcases hemb with ⟨g, hg_inj, hg_edges⟩
      refine hfree (hF_in_K.trans ⟨⟨⟨fun p ↦ g ⟨p.1, p.2⟩, fun {p₁ p₂} hp ↦ ?_⟩,
        fun p₁ p₂ hEq ↦ Prod.ext (congrArg Sigma.fst (hg_inj hEq))
          (eq_of_heq (Sigma.mk.inj_iff.mp (hg_inj hEq)).2)⟩⟩)
      let q : (i : Fin ℓ) → Fin m := fun i ↦ if i = p₁.1 then p₁.2 else p₂.2
      exact (mem_cliqueFinset_iff.mp (hg_edges q)).1
        (mem_image.mpr ⟨p₁.1, mem_univ _, by simp [q]⟩)
        (mem_image.mpr ⟨p₂.1, mem_univ _, by simp [q, Ne.symm hp]⟩)
        (hg_inj.ne fun h ↦ hp (congrArg Sigma.fst h))
    have hclique_bound : (#(J.cliqueFinset ℓ) : ℝ) ≤
        C * (d : ℝ) ^ ((ℓ : ℝ) - 1 / ((m : ℝ) ^ (ℓ - 1))) := by
      simpa [cliqueHypergraphLocal] using hHT (cliqueHypergraphLocal J ℓ) hH_free
    have hrpow_M : (M : ℝ) ≤ (d : ℝ) ^ (1 / (m : ℝ) ^ (ℓ - 1)) := by
      simpa [Nat.cast_pow] using
        rpow_inv_le_of_pow_le_local (Nat.one_le_pow (ℓ - 1) m hm) ((le_max_right 1 _).trans hd)
    have hcopy_bound : (J.labelledCopyCount (⊤ : SimpleGraph (Fin ℓ)) : ℝ) ≤
        δ_rem * (d : ℝ) ^ Fintype.card (Fin ℓ) := by
      rw [show J.labelledCopyCount (⊤ : SimpleGraph (Fin ℓ)) = ℓ.factorial * (J.cliqueFinset ℓ).card
        by simpa only [Fintype.card_fin] using J.labelledCopyCount_top (V := Fin ℓ),
        Fintype.card_fin, Nat.cast_mul]
      have hfac_C : (ℓ.factorial : ℝ) * C ≤ δ_rem * (d : ℝ) ^ (1 / (m : ℝ) ^ (ℓ - 1)) := by
        have hdiv := (div_le_iff₀ hδ_rem_pos).mp (hM.trans hrpow_M); linarith
      calc (ℓ.factorial : ℝ) * (#(J.cliqueFinset ℓ) : ℝ)
          ≤ ((ℓ.factorial : ℝ) * C) * (d : ℝ) ^ ((ℓ : ℝ) - 1 / ((m : ℝ) ^ (ℓ - 1))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hclique_bound (by positivity)
        _ ≤ (δ_rem * (d : ℝ) ^ (1 / (m : ℝ) ^ (ℓ - 1))) *
              (d : ℝ) ^ ((ℓ : ℝ) - 1 / ((m : ℝ) ^ (ℓ - 1))) := by gcongr
        _ = δ_rem * (d : ℝ) ^ ℓ := by
            rw [mul_assoc, ← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_natCast]
    obtain ⟨J₁, _, hJ₁_le, hJ₁_del, hJ₁_free⟩ := hrem J hcopy_bound
    have hJ₁_turan : ((J₁.cliqueFinset r).card : ℝ) ≤
        ((turanGraph d (ℓ - 1)).cliqueFinset r).card := by
      have hcf : J₁.CliqueFree ((ℓ - 1) + 1) := by
        rw [show (ℓ - 1) + 1 = ℓ by omega, ← Fintype.card_fin ℓ]
        exact (cliqueFree_card_iff_free_top (G := J₁) (β := Fin ℓ)).mpr hJ₁_free
      have h1 := hcf.copyCount_top_le_turanGraph r
      rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset] at h1
      exact_mod_cast h1
    let sDel := J.edgeFinset \ J₁.edgeFinset
    have hdel_bound : ((J.cliqueFinset r).card : ℝ) ≤
        ((J₁.cliqueFinset r).card : ℝ) + (sDel.card : ℝ) * (d : ℝ) ^ (r - 2) := by
      have h1 := card_cliqueFinset_deleteEdges_sub_le J sDel r hr2
      have hcl_eq : (J.deleteEdges (sDel : Set (Sym2 V))).cliqueFinset r = J₁.cliqueFinset r := by
        ext u; simp only [mem_cliqueFinset_iff, isNClique_iff, isClique_iff, Set.Pairwise, mem_coe,
          deleteEdges_adj, sDel, mem_sdiff, mem_edgeFinset]
        exact and_congr_left fun _ ↦ ⟨fun h a ha b hb hab ↦ by
          have h1 := h ha hb hab; exact by_contra fun hn ↦ h1.2 ⟨h1.1, hn⟩,
          fun h a ha b hb hab ↦ ⟨hJ₁_le (h ha hb hab), fun ⟨_, hn⟩ ↦ hn (h ha hb hab)⟩⟩
      rw [hcl_eq] at h1; exact_mod_cast h1
    calc ((J.cliqueFinset r).card : ℝ)
        ≤ ((J₁.cliqueFinset r).card : ℝ) + (sDel.card : ℝ) * (d : ℝ) ^ (r - 2) := hdel_bound
      _ ≤ ((turanGraph d (ℓ - 1)).cliqueFinset r).card +
            (η * (d : ℝ) ^ 2) * (d : ℝ) ^ (r - 2) := by gcongr
      _ = ((turanGraph d (ℓ - 1)).cliqueFinset r).card + η * (d : ℝ) ^ r := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hr2]

private lemma exists_deg_threshold_of_isEdgeCritical.{w}
    {W : Type w} [Finite W] (H : SimpleGraph W) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ)
    (hm : 2 ≤ m) (hmℓ : m ≤ ℓ) {u₀ : W}
    (hH₀_col : (H.induce ({u₀}ᶜ : Set W)).Colorable ℓ) {ζ₀ : ℝ}
    (hζ₀ : 0 < ζ₀) (hζ₀_le_half : ζ₀ ≤ 1 / (2 * (ℓ : ℝ))) :
    ∃ M_deg : ℕ, ∃ γ : ℝ, 2 ≤ M_deg ∧ 0 < γ ∧ ∀ {V' : Type} [Fintype V'] [DecidableEq V']
      (G' : SimpleGraph V') [DecidableRel G'.Adj], M_deg ≤ Fintype.card V' → H.Free G' →
      ∀ x : V', (G'.degree x : ℝ) < (1 - 1 / (ℓ : ℝ) - ζ₀) * ((Fintype.card V' : ℝ) - 1) →
      ((G'.induce (G'.neighborSet x)).copyCount (⊤ : SimpleGraph (Fin (m - 1))) : ℝ) +
        γ * ((Fintype.card V' : ℝ) - 1) ^ (m - 1) ≤
        (((turanGraph (Fintype.card V') ℓ).cliqueFinset m).card -
          ((turanGraph (Fintype.card V' - 1) ℓ).cliqueFinset m).card : ℕ) := by
  classical
  have := Fintype.ofFinite W; let H₀ : SimpleGraph ({u₀}ᶜ : Set W) := H.induce ({u₀}ᶜ : Set W)
  let r : ℕ := m - 1; obtain ⟨hr, hr1, hr_le_ℓ⟩ : 1 ≤ r ∧ r + 1 = m ∧ r ≤ ℓ - 1 := by omega
  let c_comb : ℝ := ((ℓ - 1).choose r : ℝ)
  have hc_comb_pos : 0 < c_comb := by dsimp only [c_comb]; exact_mod_cast Nat.choose_pos hr_le_ℓ
  rcases Nat.eq_or_lt_of_le hℓ with hℓ2 | hℓ3
  · obtain ⟨hm2, hr_eq1⟩ : m = 2 ∧ r = 1 := by omega
    obtain ⟨S₀, hS₀⟩ := exists_nat_ge (2 / ζ₀ + 2)
    refine ⟨max 2 S₀, ζ₀ / 2, le_max_left _ _, by positivity, fun {V'} _ _ G' _ hs _ x hxdeg ↦ ?_⟩
    set s := Fintype.card V'; have hS₀_s : 2 / ζ₀ + 2 ≤ (s : ℝ) :=
      hS₀.trans (Nat.cast_le.mpr ((le_max_right 2 S₀).trans hs))
    have hζ₀_s : 2 < ζ₀ * ((s : ℝ) - 1) := by
      have := (div_lt_iff₀ hζ₀).mp (by linarith : 2 / ζ₀ < (s : ℝ) - 1); linarith
    have hJ1 :
        (G'.induce (G'.neighborSet x)).copyCount (⊤ : SimpleGraph (Fin r)) = G'.degree x := by
      rw [copyCount_top_eq_card_cliqueFinset, hr_eq1, card_cliqueFinset_one,
        ← G'.card_neighborFinset_eq_degree]
      exact Fintype.card_of_subtype (G'.neighborFinset x) (fun y ↦ G'.mem_neighborFinset x y)
    have hT_real : ((s : ℝ) - 1) / 2 - 1 ≤ (((turanGraph s ℓ).cliqueFinset m).card -
          ((turanGraph (s - 1) ℓ).cliqueFinset m).card : ℕ) := by
      have h1 := card_cliqueFinset_turanGraph_succ_sub_ge (s - 1) ℓ r (by omega) hr_le_ℓ
      rw [show (s - 1) + 1 = s by omega, hr1, hr_eq1] at h1
      have hcast2 : 2 * (((s - 1) / 2 : ℕ) : ℝ) + (((s - 1) % 2 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        have hnat : ((2 * ((s - 1) / 2) + (s - 1) % 2 : ℕ) : ℝ) = ((s - 1 : ℕ) : ℝ) := by
          rw [Nat.div_add_mod]
        push_cast at hnat; rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
      have hrem : (((s - 1) % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.le_pred_of_lt (Nat.mod_lt (s - 1) (by omega))
      exact (by linarith : ((s : ℝ) - 1) / 2 - 1 ≤ (((s - 1) / 2 : ℕ) : ℝ)).trans
        (Nat.cast_le.mpr (by simpa [← hℓ2] using h1))
    dsimp only [r] at hJ1 ⊢; rw [hJ1, hm2, pow_one]; rw [hm2] at hT_real
    rw [(by exact_mod_cast hℓ2.symm : (ℓ : ℝ) = 2)] at hxdeg; linarith
  · let δ₁ : ℝ := ζ₀ / ((ℓ : ℝ) - 1)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hℓ3_r : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hδ₁ : 0 < δ₁ := div_pos hζ₀ hℓ_sub_pos
    have hζ₀_ℓ : ζ₀ * (ℓ : ℝ) ≤ 1 / 2 := by
      have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))).mp hζ₀_le_half; linarith
    have h1_ℓ_gt : δ₁ / 2 < 1 / (ℓ : ℝ) := by
      dsimp only [δ₁]; rw [div_div, div_lt_div_iff₀ (by positivity) hℓ_pos]; linarith
    let α : ℝ := 1 / (ℓ : ℝ) - δ₁ / 2; let β : ℝ := 1 / (ℓ : ℝ)
    let η : ℝ := c_comb * (δ₁ * (ℓ : ℝ) / 4) / (2 * (2 * (ℓ : ℝ)) ^ r)
    have hη : 0 < η := by positivity
    obtain ⟨D₀, hD₀⟩ := exists_card_cliqueFinset_le_of_colorable_free.{0} H₀ hℓ hH₀_col r hr hη
    obtain ⟨K_small, hK_small⟩ := exists_nat_ge (4 * (ℓ : ℝ) * (D₀.choose r : ℝ) + 2)
    obtain ⟨K_gap, hK_gap⟩ := exists_nat_ge (4 / δ₁ + 2 * (ℓ : ℝ) + 2)
    refine ⟨max 2 (max K_small K_gap), η, le_max_left _ _, hη,
      fun {V'} _ _ G' _ hs hfree' x hxdeg ↦ ?_⟩
    set s := Fintype.card V'; have hK_gap_s : 4 / δ₁ + 2 * (ℓ : ℝ) + 2 ≤ (s : ℝ) := hK_gap.trans
      (Nat.cast_le.mpr ((le_max_right K_small K_gap).trans ((le_max_right 2 _).trans hs)))
    have h4δ_pos : 0 < 4 / δ₁ := by positivity
    have hlb_ge1 : 1 ≤ β * ((s : ℝ) - 1) - 1 := by
      dsimp only [β]; rw [le_sub_iff_add_le, one_div_mul_eq_div, le_div_iff₀ hℓ_pos]; linarith
    have hT_real : c_comb * (β * ((s : ℝ) - 1) - 1) ^ r ≤
        (((turanGraph s ℓ).cliqueFinset m).card -
          ((turanGraph (s - 1) ℓ).cliqueFinset m).card : ℕ) := by
      have h1 := card_cliqueFinset_turanGraph_succ_sub_ge (s - 1) ℓ r (by omega) hr_le_ℓ
      rw [show (s - 1) + 1 = s by omega, hr1] at h1
      have hdiv_lb : β * ((s : ℝ) - 1) - 1 ≤ (((s - 1) / ℓ : ℕ) : ℝ) := by
        have hcast2 : ((ℓ * ((s - 1) / ℓ) + (s - 1) % ℓ : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.div_add_mod, Nat.cast_sub (by omega), Nat.cast_one]
        push_cast at hcast2
        have hrem_r : (((s - 1) % ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) - 1 := by
          have : (((s - 1) % ℓ : ℕ) : ℝ) + 1 ≤ (ℓ : ℝ) := by
            exact_mod_cast Nat.mod_lt (s - 1) (by omega)
          linarith
        dsimp only [β]; rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hℓ_pos]; linarith
      dsimp only [c_comb]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hdiv_lb r)
        hc_comb_pos.le).trans (by
          change ((ℓ - 1).choose r : ℝ) * (((s - 1) / ℓ : ℕ) : ℝ) ^ r ≤ _; exact_mod_cast h1)
    have hlin_lb : ((s : ℝ) - 1) / (2 * (ℓ : ℝ)) ≤ β * ((s : ℝ) - 1) - 1 := by
      dsimp only [β]; rw [one_div_mul_eq_div, le_sub_iff_add_le,
        div_add_one (mul_ne_zero two_ne_zero hℓ_pos.ne'), div_le_div_iff₀ (by positivity) hℓ_pos]
      nlinarith
    have hη_gap : η * ((s : ℝ) - 1) ^ r ≤
        (c_comb * (δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r) / 2 := by
      have hpow_lb := pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hlin_lb r
      rw [show η * ((s : ℝ) - 1) ^ r = (c_comb * (δ₁ * (ℓ : ℝ) / 4) *
        (((s : ℝ) - 1) / (2 * (ℓ : ℝ))) ^ r) / 2 by dsimp only [η]; rw [div_pow]; ring]
      gcongr
    let J := G'.induce (G'.neighborSet x)
    have hJ_card : Fintype.card (G'.neighborSet x) = G'.degree x := by
      rw [← G'.card_neighborFinset_eq_degree]
      exact Fintype.card_of_subtype (G'.neighborFinset x) (fun y ↦ G'.mem_neighborFinset x y)
    have hJ_copy : ((J.copyCount (⊤ : SimpleGraph (Fin r))) : ℝ) =
        ((J.cliqueFinset r).card : ℝ) := by rw [copyCount_top_eq_card_cliqueFinset]
    dsimp only [r] at hJ_copy ⊢; rw [hJ_copy]
    by_cases hd_lt : G'.degree x < D₀
    · have hJ_le_D₀ : ((J.cliqueFinset r).card : ℝ) ≤ (D₀.choose r : ℝ) := by
        have h1 := J.card_cliqueFinset_le (n := r); rw [hJ_card] at h1
        exact_mod_cast h1.trans (Nat.choose_le_choose r hd_lt.le)
      have hK_small_s : 4 * (ℓ : ℝ) * (D₀.choose r : ℝ) + 2 ≤ (s : ℝ) := hK_small.trans
        (Nat.cast_le.mpr ((le_max_left K_small K_gap).trans ((le_max_right 2 _).trans hs)))
      have hD₀_le_lin : (D₀.choose r : ℝ) ≤ ((s : ℝ) - 1) / (4 * (ℓ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hc_ge1 : (1 : ℝ) ≤ c_comb := by
        dsimp only [c_comb]; exact_mod_cast Nat.choose_pos hr_le_ℓ
      have hpow_ge := le_self_pow₀ hlb_ge1 (by omega : r ≠ 0)
      have h1 : 1 * (β * ((s : ℝ) - 1) - 1) ^ r ≤ c_comb * (β * ((s : ℝ) - 1) - 1) ^ r :=
        mul_le_mul_of_nonneg_right hc_ge1 (pow_nonneg (by linarith) r)
      have h2 : δ₁ * (ℓ : ℝ) < 2 := by
        dsimp only [δ₁]; rw [div_mul_eq_mul_div, div_lt_iff₀ hℓ_sub_pos]; linarith
      have h3 : (c_comb * (δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r) / 2 ≤
          (c_comb * (β * ((s : ℝ) - 1) - 1) ^ r) / 2 := by
        have : 0 ≤ c_comb * (β * ((s : ℝ) - 1) - 1) ^ r := by positivity
        nlinarith
      have hhalf : ((s : ℝ) - 1) / (4 * (ℓ : ℝ)) = (((s : ℝ) - 1) / (2 * (ℓ : ℝ))) / 2 := by ring
      linarith
    · push Not at hd_lt
      have hH₀_free : H₀.Free J := by
        rintro ⟨φ⟩; let f : W → V' := fun w ↦ if hw : w = u₀ then x else (φ ⟨w, hw⟩).1
        refine hfree' ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun w₁ w₂ hEq ↦ ?_⟩⟩
        · dsimp only [f]; split_ifs with ha hb hb
          · simp [ha, hb] at hab
          · exact (φ ⟨b, hb⟩).2
          · exact ((φ ⟨a, ha⟩).2 : G'.Adj x _).symm
          · exact φ.toHom.map_rel (show H₀.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
        · change f w₁ = f w₂ at hEq
          have hnot_u₀ {w : W} (hw : w ≠ u₀) (hfeq : f w = x) : False := by
            have hmem := (φ ⟨w, hw⟩).2
            rw [show (φ ⟨w, hw⟩).1 = x by simpa [f, hw] using hfeq] at hmem
            exact G'.loopless.irrefl x hmem
          by_cases h1 : w₁ = u₀ <;> by_cases h2 : w₂ = u₀
          · exact h1.trans h2.symm
          · exact False.elim (hnot_u₀ h2 (hEq.symm.trans (by simp [f, h1])))
          · exact False.elim (hnot_u₀ h1 (hEq.trans (by simp [f, h2])))
          · exact Subtype.ext_iff.mp
              (φ.injective (Subtype.ext (by simpa [f, h1, h2] using hEq)))
      have hJ_bound := hD₀ J (hJ_card.symm ▸ hd_lt) hH₀_free
      rw [hJ_card] at hJ_bound; set d : ℕ := G'.degree x
      have hT_deg : (((turanGraph d (ℓ - 1)).cliqueFinset r).card : ℝ) ≤
          c_comb * ((d : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ r := by
        have h1 := card_cliqueFinset_turanGraph_le_choose_mul_pow d (ℓ - 1) r (by omega)
        have hdiv : ((d / (ℓ - 1) : ℕ) : ℝ) + 1 ≤ (d : ℝ) / ((ℓ : ℝ) - 1) + 1 := by
          have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hcast, add_le_add_iff_right, le_div_iff₀ (by exact_mod_cast (by omega : 0 < ℓ - 1))]
          exact_mod_cast Nat.div_mul_le_self d (ℓ - 1)
        exact (Nat.cast_le.mpr h1).trans (by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv r) hc_comb_pos.le)
      have hd_div : (d : ℝ) / ((ℓ : ℝ) - 1) + 1 ≤ α * ((s : ℝ) - 1) := by
        have hcoef : (1 - 1 / (ℓ : ℝ) - ζ₀) / ((ℓ : ℝ) - 1) = β - δ₁ := by
          dsimp only [β, δ₁]; field_simp [hℓ_pos.ne', hℓ_sub_pos.ne']
        have hd_le1 : (d : ℝ) / ((ℓ : ℝ) - 1) ≤ (β - δ₁) * ((s : ℝ) - 1) := by
          rw [← hcoef, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hxdeg.le hℓ_sub_pos.le
        have h2 : 2 / δ₁ ≤ (s : ℝ) - 1 := by
          have := div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hδ₁.le; linarith
        rw [div_le_iff₀ hδ₁, mul_comm] at h2; dsimp only [α]; linarith
      have hd_le_twice : (d : ℝ) ≤ (2 * (ℓ : ℝ)) * (β * ((s : ℝ) - 1) - 1) := by
        have h1 : (1 - 1 / (ℓ : ℝ) - ζ₀) * ((s : ℝ) - 1) ≤ 1 * ((s : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right
            (by linarith [show (0 : ℝ) ≤ 1 / (ℓ : ℝ) by positivity, hζ₀.le]) (by linarith)
        have hℓβ : (ℓ : ℝ) * (β * ((s : ℝ) - 1) - 1) = ((s : ℝ) - 1) - (ℓ : ℝ) := by
          dsimp only [β]; field_simp [hℓ_pos.ne']
        linarith
      have hgap_lin : (δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ≤
          (β * ((s : ℝ) - 1) - 1) - α * ((s : ℝ) - 1) := by
        have h4 : 4 / δ₁ ≤ (s : ℝ) - 1 := by linarith
        rw [div_le_iff₀ hδ₁, mul_comm] at h4
        have h2 : (δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1)) = (δ₁ / 4) * ((s : ℝ) - 1) := by
          dsimp only [β]; field_simp [hℓ_pos.ne']
        have : 0 ≤ δ₁ * (ℓ : ℝ) / 4 := by positivity
        dsimp only [α]; linarith
      have hc_lt1 : δ₁ * (ℓ : ℝ) / 4 < 1 := by
        dsimp only [δ₁]; rw [div_mul_eq_mul_div, div_div, div_lt_one (by positivity)]; linarith
      have h_α_pow : (α * ((s : ℝ) - 1)) ^ r ≤
          (1 - δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r := by
        have h_pow_r : (1 - δ₁ * (ℓ : ℝ) / 4) ^ r ≤ 1 - δ₁ * (ℓ : ℝ) / 4 :=
          pow_le_of_le_one (sub_nonneg.mpr hc_lt1.le) (sub_le_self _ (by positivity)) (by omega)
        have hnn : 0 ≤ α * ((s : ℝ) - 1) := mul_nonneg (by dsimp only [α]; linarith) (by linarith)
        have hbase : α * ((s : ℝ) - 1) ≤ (1 - δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) := by
          linarith
        exact (pow_le_pow_left₀ hnn hbase r).trans (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right h_pow_r (pow_nonneg (by linarith) r))
      have hT_deg' : (((turanGraph d (ℓ - 1)).cliqueFinset r).card : ℝ) ≤
          c_comb * ((1 - δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r) :=
        hT_deg.trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hd_div r) hc_comb_pos.le).trans
          (mul_le_mul_of_nonneg_left h_α_pow hc_comb_pos.le))
      have hη_d : η * (d : ℝ) ^ r ≤
          (c_comb * (δ₁ * (ℓ : ℝ) / 4) / 2) * (β * ((s : ℝ) - 1) - 1) ^ r := by
        have hpow_d : (d : ℝ) ^ r ≤ ((2 * (ℓ : ℝ)) * (β * ((s : ℝ) - 1) - 1)) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_twice r
        refine (mul_le_mul_of_nonneg_left hpow_d hη.le).trans_eq ?_
        dsimp only [η]; rw [mul_pow, mul_pow]
        have hne : (2 : ℝ) ^ r * (ℓ : ℝ) ^ r ≠ 0 := by positivity
        field_simp [hne]; ring
      have hpos_rhs : 0 < c_comb * (δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r :=
        mul_pos (mul_pos hc_comb_pos (by positivity)) (pow_pos (by linarith) r)
      linarith [show c_comb * ((1 - δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r) +
        (c_comb * (δ₁ * (ℓ : ℝ) / 4) / 2) * (β * ((s : ℝ) - 1) - 1) ^ r =
        c_comb * (β * ((s : ℝ) - 1) - 1) ^ r -
          (c_comb * (δ₁ * (ℓ : ℝ) / 4) * (β * ((s : ℝ) - 1) - 1) ^ r) / 2 by ring]

private lemma exists_colorable_of_copyCount_top_ge_turanGraph.{w}
    {W : Type w} (H : SimpleGraph W) {ℓ m : ℕ} (_hℓ : 2 ≤ ℓ)
    (hm : 2 ≤ m) (_hmℓ : m ≤ ℓ) {ζ ζ₀ γ : ℝ} (hζ₀ : 0 < ζ₀) (hζ₀_le_ζ : ζ₀ ≤ ζ) (hγ : 0 < γ)
    {N₁ M_deg : ℕ}
    (hdeg : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₁ ≤ Fintype.card V → H.Free G →
      (1 - 1 / (ℓ : ℝ) - ζ) * ((Fintype.card V : ℝ) - 1) ≤ (G.minDegree : ℝ) → G.Colorable ℓ)
    (hdeg_step : ∀ {V' : Type} [Fintype V'] [DecidableEq V']
      (G' : SimpleGraph V') [DecidableRel G'.Adj], M_deg ≤ Fintype.card V' → H.Free G' →
      ∀ x : V', (G'.degree x : ℝ) < (1 - 1 / (ℓ : ℝ) - ζ₀) * ((Fintype.card V' : ℝ) - 1) →
      ((G'.induce (G'.neighborSet x)).copyCount (⊤ : SimpleGraph (Fin (m - 1))) : ℝ) +
        γ * ((Fintype.card V' : ℝ) - 1) ^ (m - 1) ≤
        (((turanGraph (Fintype.card V') ℓ).cliqueFinset m).card -
          ((turanGraph (Fintype.card V' - 1) ℓ).cliqueFinset m).card : ℕ)) :
    ∃ N₀ : ℕ, ℓ ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n), H.Free G →
      (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin m)) ≤
        G.copyCount (⊤ : SimpleGraph (Fin m)) → G.Colorable ℓ := by
  classical
  let r : ℕ := m - 1; obtain ⟨hr, hr1⟩ : 1 ≤ r ∧ r + 1 = m := by omega
  let ζ_pot : ℝ := min ζ₀ γ; have hζ_pot : 0 < ζ_pot := lt_min hζ₀ hγ
  have hζ_pot_le_γ : ζ_pot ≤ γ := min_le_right _ _; let M : ℕ := max N₁ (max M_deg m)
  obtain ⟨K, hK⟩ := exists_nat_ge (max 2 ((M.choose m : ℝ) * (1 + 1 / ζ_pot) + 2))
  have hK_bound : (M.choose m : ℝ) * (1 + 1 / ζ_pot) + 2 ≤ (K : ℝ) := (le_max_right 2 _).trans hK
  refine ⟨max ℓ (max M (K + m)), le_max_left _ _, fun n hn G hfree hcopy ↦ ?_⟩
  have hM_le_n : M ≤ n := (le_max_left M (K + m)).trans ((le_max_right ℓ _).trans hn)
  have hKm_le_n : K + m ≤ n := (le_max_right M (K + m)).trans ((le_max_right ℓ _).trans hn)
  have hiso_u : G.induce ((univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
    ⟨⟨Subtype.val, fun v ↦ ⟨v, mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let P : Finset (Finset (Fin n)) := univ.filter fun S ↦ M ≤ S.card ∧
    ζ_pot * ((n.choose m : ℝ) - (S.card.choose m : ℝ)) ≤
      ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) -
        ((turanGraph S.card ℓ).copyCount (⊤ : SimpleGraph (Fin m)) : ℝ)
  have huniv_mem : univ ∈ P := by
    rw [mem_filter, card_univ, Fintype.card_fin, sub_self, mul_zero,
      copyCount_iso_congr hiso_u .refl]
    exact ⟨mem_univ _, hM_le_n, sub_nonneg_of_le (Nat.cast_le.mpr hcopy)⟩
  obtain ⟨S, hSP, hS_min⟩ := exists_min_image P Finset.card ⟨univ, huniv_mem⟩
  rcases mem_filter.mp hSP with ⟨-, hSM, hS_surp⟩
  let GS := G.induce (S : Set (Fin n))
  have hcard_S : Fintype.card (S : Set (Fin n)) = S.card := Fintype.card_coe S
  have hN₁_le_S : N₁ ≤ S.card := (le_max_left N₁ _).trans hSM
  have hMdeg_le_S : M_deg ≤ S.card := (le_max_left M_deg m).trans ((le_max_right N₁ _).trans hSM)
  have hm_le_S : m ≤ S.card := (le_max_right M_deg m).trans ((le_max_right N₁ _).trans hSM)
  have hS_ne : Nonempty (S : Set (Fin n)) := (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
  have hS_free : H.Free GS := fun h ↦ hfree (h.trans ⟨Copy.induce G (S : Set (Fin n))⟩)
  have hS_minDeg : (1 - 1 / (ℓ : ℝ) - ζ₀) * ((S.card : ℝ) - 1) ≤ (GS.minDegree : ℝ) := by
    by_contra hlt; push Not at hlt
    obtain ⟨x, hx⟩ := exists_minimal_degree_vertex GS; rw [hx] at hlt
    let S' := S.erase x.1; let GS' := G.induce (S' : Set (Fin n))
    have hS'_card : S'.card = S.card - 1 := card_erase_of_mem x.2
    have hS_gt_M : M < S.card := by
      by_contra hle; have hS_eq_M : S.card = M := by omega
      have hG_le : (GS.copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) ≤ (M.choose m : ℝ) := by
        have h1 := GS.copyCount_top_le_card_choose m; rw [hcard_S, hS_eq_M] at h1; exact_mod_cast h1
      rw [hS_eq_M] at hS_surp
      have hdiv := (le_div_iff₀' hζ_pot).mpr (by linarith [show (0 : ℝ) ≤
        ((turanGraph M ℓ).copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) by positivity] :
          ζ_pot * ((n.choose m : ℝ) - (M.choose m : ℝ)) ≤ (M.choose m : ℝ))
      have h2K : 2 ≤ K := Nat.cast_le.mp ((le_max_left 2 _).trans hK)
      have hchoose_K : ∀ d, K < (K + (d + 2)).choose (d + 2) := fun d ↦ by
        induction d with
        | zero =>
          have h2c : (K + 2).choose 2 * 2 = (K + 2) * (K + 1) := by
            rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
          nlinarith
        | succ d ihd =>
          rw [show K + (d + 1 + 2) = (K + (d + 2)) + 1 by omega,
            show d + 1 + 2 = (d + 2) + 1 by omega, Nat.choose_succ_succ]; omega
      have hn_choose : (K : ℝ) < (n.choose m : ℝ) := by
        have hlt_K : K < (K + m).choose m := (show (m - 2) + 2 = m by omega) ▸ hchoose_K (m - 2)
        exact_mod_cast lt_of_lt_of_le hlt_K (Nat.choose_le_choose m hKm_le_n)
      linarith [show (M.choose m : ℝ) / ζ_pot = (M.choose m : ℝ) * (1 / ζ_pot) by ring]
    have hiso_compl : GS' ≃g GS.induce ({x}ᶜ : Set (S : Set (Fin n))) :=
      ⟨⟨fun v ↦ ⟨⟨v.1, mem_of_mem_erase v.2⟩,
          fun h ↦ (mem_erase.mp v.2).1 (congrArg Subtype.val h)⟩,
        fun v ↦ ⟨v.1.1, mem_erase.mpr ⟨fun h ↦ v.2 (Subtype.ext h), v.1.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have hstep_deg := hdeg_step GS (hcard_S.symm ▸ hMdeg_le_S) hS_free x (hcard_S.symm ▸ hlt)
    rw [hcard_S, ← hS'_card] at hstep_deg
    have hGS_del_real : (GS.copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) ≤
        (GS'.copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) +
          ((GS.induce (GS.neighborSet x)).copyCount (⊤ : SimpleGraph (Fin (m - 1))) : ℝ) := by
      have h1 := card_cliqueFinset_induce_compl_add_le GS x r; dsimp only [r] at h1; rw [hr1] at h1
      rw [copyCount_iso_congr hiso_compl (RelIso.refl _), copyCount_top_eq_card_cliqueFinset,
        copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]; exact_mod_cast h1
    have hT_diff_real : (((turanGraph S.card ℓ).cliqueFinset m).card -
        ((turanGraph S'.card ℓ).cliqueFinset m).card : ℕ) ≤
        ((turanGraph S.card ℓ).copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) -
        ((turanGraph S'.card ℓ).copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) := by
      rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset, Nat.cast_sub (by
        let emb : Fin S'.card ↪ Fin S.card := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
        refine card_le_card_of_injOn (fun K ↦ K.map emb) (fun K hK ↦ ?_)
          (fun _ _ _ _ hEq ↦ Finset.map_inj.mp hEq)
        rcases (turanGraph S'.card ℓ).isNClique_iff.mp (mem_cliqueFinset_iff.mp hK) with ⟨hcl, hc⟩
        rw [Finset.mem_coe, mem_cliqueFinset_iff, (turanGraph S.card ℓ).isNClique_iff]
        exact ⟨fun _ ha _ hb hab ↦ by
          rcases mem_map.mp (mem_coe.mp ha) with ⟨a', ha', rfl⟩
          rcases mem_map.mp (mem_coe.mp hb) with ⟨b', hb', rfl⟩
          exact hcl ha' hb' fun h ↦ hab (congrArg emb h), by rw [card_map, hc]⟩)]
    have hchoose_diff :
        (S.card.choose m : ℝ) - (S'.card.choose m : ℝ) ≤ ((S.card : ℝ) - 1) ^ (m - 1) := by
      have hcast1 : (S.card.choose m : ℝ) = (S'.card.choose m : ℝ) + (S'.card.choose r : ℝ) := by
        exact_mod_cast (show S.card.choose m = S'.card.choose m + S'.card.choose r by
          rw [show S.card = S'.card + 1 by omega, ← hr1, Nat.choose_succ_succ, add_comm])
      have hcast3 : (S'.card.choose r : ℝ) ≤ ((S.card : ℝ) - 1) ^ (m - 1) := by
        rw [← (show (S'.card : ℝ) = (S.card : ℝ) - 1 by
          rw [hS'_card, Nat.cast_sub (by omega), Nat.cast_one])]
        exact_mod_cast Nat.choose_le_pow S'.card r
      linarith
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
    have hmul1 := mul_le_mul_of_nonneg_left (by linarith : (n.choose m : ℝ) -
      (S'.card.choose m : ℝ) ≤ ((n.choose m : ℝ) - (S.card.choose m : ℝ)) +
        ((S.card : ℝ) - 1) ^ (m - 1)) hζ_pot.le
    have hmul2 := mul_le_mul_of_nonneg_right hζ_pot_le_γ (pow_nonneg (sub_nonneg.mpr h1) (m - 1))
    have := hS_min S' (by rw [mem_filter]; exact ⟨mem_univ _, by omega, by linarith⟩); omega
  have hS_col : GS.Colorable ℓ := hdeg GS (hcard_S.symm ▸ hN₁_le_S) hS_free <| hcard_S.symm ▸
    (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ S.card)))).trans hS_minDeg
  have hS_turan_real : (GS.copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) ≤
      ((turanGraph S.card ℓ).copyCount (⊤ : SimpleGraph (Fin m)) : ℝ) := by
    have h1 := hS_col.copyCount_top_le_turanGraph m; rw [hcard_S] at h1; exact_mod_cast h1
  have hsub := nonpos_of_mul_nonpos_right
    (by linarith : ζ_pot * ((n.choose m : ℝ) - (S.card.choose m : ℝ)) ≤ 0) hζ_pot
  have hS_eq_n : S.card = n := by
    by_contra hne; have hlt_n : S.card < n := lt_of_le_of_ne (by simpa using card_le_univ S) hne
    have hchoose_lt : S.card.choose m < n.choose m := lt_of_lt_of_le
      (show S.card.choose m < (S.card + 1).choose m by
        rw [← hr1, ← Nat.succ_eq_add_one, Nat.choose_succ_succ]
        have := Nat.choose_pos (show r ≤ S.card by omega); omega) (Nat.choose_le_choose m hlt_n)
    linarith [show (S.card.choose m : ℝ) < (n.choose m : ℝ) by exact_mod_cast hchoose_lt]
  have hS_univ : S = univ := eq_univ_of_card S (by simpa using hS_eq_n)
  exact ((hS_univ ▸ hS_col : (G.induce ((univ : Finset (Fin n)) : Set (Fin n))).Colorable ℓ)).of_hom
    hiso_u.symm.toHom

/-- **Ma–Qiu theorem (2020).** Let `H` be a finite edge-critical simple graph with
`H.chromaticNumber = k`, and let `2 ≤ m < k`. For all sufficiently large `n`:
1. `generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H` equals the number of unlabelled
   copies of `K_m` in the Turán graph `turanGraph n (k - 1)`.
2. Every `H`-free graph `G` on `Fin n` attaining this maximum is isomorphic to
   `turanGraph n (k - 1)`. -/
theorem exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
    {W : Type*} [Finite W] (H : SimpleGraph W) (hcrit : H.IsEdgeCritical)
    {k m : ℕ} (hm : 2 ≤ m) (hmk : m < k) (hχ : H.chromaticNumber = (k : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H =
        (turanGraph n (k - 1)).copyCount (⊤ : SimpleGraph (Fin m)) ∧
      ∀ G : SimpleGraph (Fin n), H.Free G → G.copyCount (⊤ : SimpleGraph (Fin m)) =
          generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H →
        Nonempty (G ≃g turanGraph n (k - 1)) := by
  classical
  have := Fintype.ofFinite W; let ℓ : ℕ := k - 1; obtain ⟨hℓ, hmℓ⟩ : 2 ≤ ℓ ∧ m ≤ ℓ := by omega
  have hχ' : H.chromaticNumber = (ℓ + 1 : ℕ) := by rw [hχ, show k = ℓ + 1 by omega]
  obtain ⟨u₀, _, _, hdel_col⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ').mp hcrit
  have hH₀_col : (H.induce ({u₀}ᶜ : Set W)).Colorable ℓ :=
    hdel_col.of_hom ⟨Subtype.val, fun {a b} hab ↦ by
      simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨hab, by rintro (⟨ha, _⟩ | ⟨_, hb⟩); exacts [a.2 ha, b.2 hb]⟩⟩
  obtain ⟨ζ, _, N₁, hdeg⟩ := exists_colorable_of_isEdgeCritical_minDegree_ge.{0} H hcrit hℓ hχ'
  obtain ⟨M_deg, γ, _, hγ, hdeg_step⟩ :=
    exists_deg_threshold_of_isEdgeCritical H hℓ hm hmℓ hH₀_col (by positivity) (min_le_right _ _)
  obtain ⟨N₀, hℓ_le_N₀, h_claim⟩ := exists_colorable_of_copyCount_top_ge_turanGraph
    H hℓ hm hmℓ (by positivity) (min_le_left _ _) hγ hdeg hdeg_step
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hex_eq : generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H =
      (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin m)) := by
    refine le_antisymm ?_ (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
      (free_turanGraph_of_chromaticNumber_eq (by omega) hχ' n))
    rw [generalizedExtremalNumber_le_iff]; intro G hfree; by_contra hlt; push Not at hlt
    have hle := (h_claim n hn G hfree hlt.le).copyCount_top_le_turanGraph m
    rw [Fintype.card_fin] at hle; exact not_lt_of_ge hle hlt
  refine ⟨hex_eq, fun G hfree heq ↦ ?_⟩; rw [hex_eq] at heq
  have hiso := (h_claim n hn G hfree heq.ge).exists_isIso_turanGraph_of_copyCount_top_eq hm hmℓ
    (by rw [Fintype.card_fin]; exact hℓ_le_N₀.trans hn) (by rw [Fintype.card_fin]; exact heq)
  rw [Fintype.card_fin] at hiso; simpa [ℓ] using hiso

end MaQiuEdgeCritical

/-! ### 4. Concrete Witnesses on `K_3` and `K_4` -/

section Witnesses

/-- Positive witness: the complete graph `⊤ : SimpleGraph (Fin 4)` is edge-critical. -/
theorem isEdgeCritical_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsEdgeCritical := by
  have hχ : (⊤ : SimpleGraph (Fin 4)).chromaticNumber = (3 + 1 : ℕ) := by simp
  rw [isEdgeCritical_iff_exists_adj_colorable hχ]; refine ⟨0, 1, by decide, ⟨Coloring.mk
    (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (0 : Fin 3) else if i = 2 then 1 else 2) ?_⟩⟩
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [deleteEdges_adj]

/-- Mantel's theorem recovered from Ma–Qiu (`k = 3, m = 2`): for all sufficiently large `n`,
`ex(n, K_2, K_3)` equals the number of edges in `turanGraph n 2`, with `turanGraph n 2` as the
unique extremal graph up to isomorphism. -/
theorem generalizedExtremalNumber_top_fin_two_top_fin_three_eventually :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) =
        (turanGraph n 2).copyCount (⊤ : SimpleGraph (Fin 2)) ∧
      ∀ G : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 3)).Free G →
        G.copyCount (⊤ : SimpleGraph (Fin 2)) =
          generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) →
        Nonempty (G ≃g turanGraph n 2) :=
  exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
    (⊤ : SimpleGraph (Fin 3)) isEdgeCritical_top_fin_three (k := 3) (m := 2)
    (by omega) (by omega) (by simp)

/-- Triangle-counting specialization of Ma–Qiu (`k = 4, m = 3`): for all sufficiently large `n`,
`ex(n, K_3, K_4)` equals the number of triangles in `turanGraph n 3`, with `turanGraph n 3` as
the unique extremal graph up to isomorphism. -/
theorem generalizedExtremalNumber_top_fin_three_top_fin_four_eventually :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) =
        (turanGraph n 3).copyCount (⊤ : SimpleGraph (Fin 3)) ∧
      ∀ G : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 4)).Free G →
        G.copyCount (⊤ : SimpleGraph (Fin 3)) =
          generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) →
        Nonempty (G ≃g turanGraph n 3) :=
  exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
    (⊤ : SimpleGraph (Fin 4)) isEdgeCritical_top_fin_four (k := 4) (m := 3)
    (by omega) (by omega) (by simp)

end Witnesses


end SimpleGraph
