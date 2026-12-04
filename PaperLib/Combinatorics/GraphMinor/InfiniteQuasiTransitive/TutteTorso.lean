module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TwoSep
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Level-2 Tutte Torso Classification
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

private lemma enat_le {a : ℕ∞} {n : ℕ} (h : a < (n + 1 : ℕ)) : a ≤ n := by
  cases a with
  | top => exact (not_top_lt h).elim
  | coe m => exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast h)

private lemma adj_of_walk_pair {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z = a ∨ z = b) : G.Adj a b := by
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ z _ hxz _ =>
    exact (hp z (by simp)).elim (fun h ↦ (hxz.ne h.symm).elim) (· ▸ hxz)

private lemma comp_sub {G : SimpleGraph V} {A B S : Set V}
    (hsep : G.IsSeparation A B) (hS : A ∩ B = S) {a : V} (ha : a ∈ A \ B) :
    (G.componentComplMk (fun h : a ∈ S ↦ ha.2 (hS.symm ▸ h).2) : Set V) ⊆ A \ B := by
  rintro y ⟨_, hy⟩
  obtain ⟨q⟩ := ConnectedComponent.exact hy.symm
  exact walk_subset_sdiff_left hsep ha (q.map ⟨fun z ↦ ⟨z.1, by rw [hS]; exact z.2⟩, id⟩)

private def IndPath (K : SimpleGraph V) (A : Set V) (u v : V) (k : ℕ)
    (f : Fin (k + 1) → V) : Prop :=
  Function.Injective f ∧ Set.range f = A ∧ f 0 = u ∧ f (Fin.last k) = v ∧
  ∀ i j, K.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

private def gfun {k₁ k₂ m : ℕ} (hm : m ≤ k₁ + k₂ + 1)
    (f₁ : Fin (k₁ + 1) → V) (f₂ : Fin (k₂ + 1) → V) (i : Fin m) : V :=
  if h : i.1 ≤ k₁ then f₁ ⟨i.1, by omega⟩ else f₂ ⟨i.1 - k₁, by omega⟩

private lemma glue {K : SimpleGraph V} {A₁ A₂ : Set V} {u c v : V} {k₁ k₂ m : ℕ}
    (hm : m ≤ k₁ + k₂ + 1) (hno : ∀ x ∈ A₁ \ A₂, ∀ y ∈ A₂ \ A₁, ¬ K.Adj x y)
    {f₁ : Fin (k₁ + 1) → V} (h₁ : IndPath K A₁ u c k₁ f₁)
    {f₂ : Fin (k₂ + 1) → V} (h₂ : IndPath K A₂ c v k₂ f₂)
    (hI : (m = k₁ + k₂ + 1 ∧ A₁ ∩ A₂ = {c}) ∨
      (m = k₁ + k₂ ∧ v = u ∧ 2 ≤ k₁ ∧ 2 ≤ k₂ ∧ A₁ ∩ A₂ = {u, c})) :
    Function.Injective (gfun hm f₁ f₂) ∧ Set.range (gfun hm f₁ f₂) = A₁ ∪ A₂ ∧
    ∀ i j, K.Adj (gfun hm f₁ f₂ i) (gfun hm f₁ f₂ j) ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨
      (m = k₁ + k₂ ∧ v = u ∧
        ((i.1 = 0 ∧ j.1 = m - 1) ∨ (j.1 = 0 ∧ i.1 = m - 1))) := by
  rcases h₁ with ⟨h₁i, rfl, rfl, rfl, h₁a⟩; rcases h₂ with ⟨h₂i, rfl, h₂0, h₂k, h₂a⟩
  have hm1 : k₁ < m := by rcases hI with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hcyc : m ≠ k₁ + k₂ ∨ 2 ≤ k₁ ∧ 2 ≤ k₂ := by
    rcases hI with ⟨rfl, _⟩ | ⟨_, _, h1, h2, _⟩
    · exact .inl (by omega)
    · exact .inr ⟨h1, h2⟩
  have he : ∀ {x}, x ∈ Set.range f₁ → x ∈ Set.range f₂ →
      x = f₁ (Fin.last k₁) ∨ m = k₁ + k₂ ∧ v = f₁ 0 ∧ x = f₁ 0 := fun h1 h2 ↦ by
    rcases hI with ⟨_, h⟩ | ⟨hm', hv, _, _, h⟩
    · exact .inl ((Set.ext_iff.mp h _).mp ⟨h1, h2⟩)
    · exact ((Set.ext_iff.mp h _).mp ⟨h1, h2⟩).elim (fun h ↦ .inr ⟨hm', hv, h⟩) .inl
  have h₂e : ∀ j, f₂ j ∈ Set.range f₁ →
      j.1 = 0 ∨ m = k₁ + k₂ ∧ v = f₁ 0 ∧ j.1 = k₂ := fun j hj ↦
    (he hj ⟨j, rfl⟩).elim (fun h ↦ .inl (congrArg Fin.val (h₂i (h.trans h₂0.symm))))
      fun ⟨hm', hv, h⟩ ↦
        .inr ⟨hm', hv, congrArg Fin.val (h₂i (h.trans (hv.symm.trans h₂k.symm)))⟩
  refine ⟨fun i j hij ↦ ?_, ?_, fun i j ↦ ?_⟩
  · wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this j i hij.symm (by omega)).symm
    dsimp only [gfun] at hij; split_ifs at hij with hi hj
    · exact Fin.ext (by have := h₁i hij; simp_all)
    · have := h₂e ⟨j.1 - k₁, by omega⟩ ⟨_, hij⟩; simp at this; omega
    · omega
    · exact Fin.ext (by have := h₂i hij; simp at this; omega)
  · ext z; refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; dsimp only [gfun]
      split_ifs <;> [exact .inl ⟨_, rfl⟩; exact .inr ⟨_, rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨⟨i.1, by omega⟩, by simp [gfun, Nat.le_of_lt_succ i.2]⟩
      · by_cases hj0 : j.1 = 0
        · exact ⟨⟨k₁, hm1⟩, by
            simp only [gfun, le_refl, ↓reduceDIte, show j = 0 from Fin.ext hj0, h₂0]; rfl⟩
        · by_cases hjk : m = k₁ + k₂ ∧ v = f₁ 0 ∧ j.1 = k₂
          · exact ⟨⟨0, by omega⟩, by
              simp [gfun, show j = Fin.last k₂ from Fin.ext hjk.2.2, h₂k, hjk.2.1]⟩
          · exact ⟨⟨k₁ + j.1, by
              rcases hI with ⟨rfl, _⟩ | ⟨rfl, rfl, _, _, _⟩
              · omega
              · have : j.1 ≠ k₂ := fun h ↦ hjk ⟨rfl, rfl, h⟩; omega⟩,
              by simp [gfun, show ¬ (k₁ + j.1 ≤ k₁) by omega]⟩
  · wlog hle : i.1 ≤ j.1 generalizing i j
    · rw [adj_comm, this j i (by omega)]; tauto
    dsimp only [gfun]; split_ifs with hi hj
    · rw [h₁a]; simp; omega
    · by_cases hik : i.1 = k₁
      · rw [show (⟨i.1, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ from Fin.ext hik,
          ← h₂0, h₂a]; simp; omega
      · by_cases hc : m = k₁ + k₂ ∧ v = f₁ 0 ∧ i.1 = 0
        · rw [show (⟨i.1, by omega⟩ : Fin (k₁ + 1)) = 0 from Fin.ext hc.2.2,
            ← hc.2.1, ← h₂k, h₂a]; simp; omega
        · refine ⟨fun h ↦ absurd h (hno _ ⟨⟨_, rfl⟩, fun h2 ↦ (he ⟨_, rfl⟩ h2).elim
            (fun h ↦ hik (congrArg Fin.val (h₁i h)))
            fun ⟨hm', hv, h⟩ ↦ hc ⟨hm', hv, congrArg Fin.val (h₁i h)⟩⟩
            _ ⟨⟨_, rfl⟩, fun h1 ↦ by have := h₂e _ h1; simp at this; omega⟩), ?_⟩
          rintro (h | h | ⟨hm', hv, ⟨hi0, _⟩ | ⟨_, _⟩⟩) <;>
            first | exact (hc ⟨hm', hv, hi0⟩).elim | omega
    · omega
    · rw [h₂a]; simp; omega

private lemma indPath {K : SimpleGraph V}
    (h2 : K.IsVertexConnected 2) (hempty : nestedTwoSeps K = ∅) :
    ∀ (L : ℕ) (A B : Set V), K.IsSeparation A B → (B \ A).Nonempty →
      ∀ (u v : V), u ≠ v → ∀ (hI : A ∩ B = {u, v}),
      ∀ (p : (K.induce A).Walk ⟨u, (hI.symm ▸ Set.mem_insert u _).1⟩
        ⟨v, (hI.symm ▸ Set.mem_insert_of_mem u rfl).1⟩), p.length ≤ L →
      ∃ k f, IndPath K A u v k f := by
  classical
  intro L; induction L using Nat.strongRecOn with
  | ind L ih =>
    intro A B hsep hBne u v huv hI p hlen
    have ⟨hu1, hu2⟩ : u ∈ A ∩ B := hI.symm ▸ Set.mem_insert u _
    have ⟨hv1, hv2⟩ : v ∈ A ∩ B := hI.symm ▸ Set.mem_insert_of_mem u rfl
    by_cases hAne : (A \ B).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
      let C₀ : K.ComponentCompl ({u, v} : Set V) :=
        K.componentComplMk fun h ↦ ha₀.2 (hI.symm ▸ h).2
      let C₁ : K.ComponentCompl ({u, v} : Set V) :=
        K.componentComplMk fun h ↦ hb₀.2 (hI.symm ▸ h).1
      have hC₀ : (C₀ : Set V) ⊆ A \ B := comp_sub hsep hI ha₀
      have hC₁ : (C₁ : Set V) ⊆ B \ A :=
        comp_sub hsep.symm (Set.inter_comm _ _ ▸ hI) hb₀
      have hC₁_ne : C₁ ≠ C₀ := fun h ↦ hb₀.2 (hC₀ (h ▸ ⟨_, rfl⟩)).1
      have hcs := componentSep_mem_twoSeps C₀ C₁ hC₁_ne
      have hcs_not : componentSep C₀ ∉ nestedTwoSeps K := hempty ▸ Set.notMem_empty _
      have hC₀_eq : (C₀ : Set V) = A \ B := Set.Subset.antisymm hC₀ fun y hy ↦
        by_contra fun hyC₀ ↦ by
          have hyn : y ∉ ({u, v} : Set V) := fun h ↦ hy.2 (hI.symm ▸ h).2
          exact hcs_not (componentSep_mem_nestedTwoSeps_of_adj_or_three h2 huv C₀ hcs
            (.inr ⟨C₁, K.componentComplMk hyn, hC₁_ne.symm,
              fun h ↦ hyC₀ (h ▸ ⟨hyn, rfl⟩),
              fun h ↦ (hC₁ (h ▸ ⟨hyn, rfl⟩)).2 hy.1⟩))
      obtain ⟨t₀, ht₀, hcross₀⟩ : ∃ t ∈ twoSeps K, ¬ SepNested (componentSep C₀) t := by
        by_contra h; push Not at h; exact hcs_not ⟨hcs, h⟩
      obtain ⟨-, hopp₀, c, d, -, hcd₀, hc₀, hd₀⟩ :=
        crossing_componentSep_structure h2 huv C₀ hcs ht₀ hcross₀
      obtain ⟨t, ht, hcd, hu_t, hv_t⟩ : ∃ t ∈ twoSeps K, t.1 ∩ t.2 = {c, d} ∧
          u ∈ t.1 \ t.2 ∧ v ∈ t.2 \ t.1 :=
        hopp₀.elim (fun ⟨hu, hv⟩ ↦ ⟨t₀, ht₀, hcd₀, hu, hv⟩) fun ⟨hv, hu⟩ ↦
          ⟨t₀.swap, twoSeps_swap ht₀, by simpa [Set.inter_comm] using hcd₀, hu, hv⟩
      have hc_s := hC₀ (componentSep_sdiff_left C₀ ▸ hc₀)
      have hd_not1 : d ∉ A := fun hd1 ↦ by
        by_cases hd2 : d ∈ B
        · exact hd₀.2 (.inr (hI ▸ ⟨hd1, hd2⟩))
        · exact hd₀.2 (.inl (hC₀_eq.symm ▸ ⟨hd1, hd2⟩))
      have hc1 := hc_s.1
      have ⟨hct1, hct2⟩ : c ∈ t.1 ∩ t.2 := hcd.symm ▸ Set.mem_insert c _
      have hc_p : (⟨c, hc1⟩ : A) ∈ p.support := by
        obtain ⟨z, hz, hzI⟩ :=
          ht.1.exists_mem_inter_of_walk hu_t.1 hv_t.1 (p.map ⟨Subtype.val, id⟩)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hz)
        exact (hcd ▸ hzI).elim
          (fun h ↦ (show w = (⟨c, hc1⟩ : A) from Subtype.ext h) ▸ hw)
          fun h ↦ (hd_not1 (h ▸ w.2)).elim
      let q₁ := p.takeUntil ⟨c, hc1⟩ hc_p
      let q₂ := p.dropUntil ⟨c, hc1⟩ hc_p
      have hsum : q₁.length + q₂.length = p.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hq₁ : 0 < q₁.length := Nat.pos_of_ne_zero fun h ↦ by
        have := congrArg Subtype.val (Walk.eq_of_length_eq_zero h); simp_all
      have hq₂ : 0 < q₂.length := Nat.pos_of_ne_zero fun h ↦ by
        have := congrArg Subtype.val (Walk.eq_of_length_eq_zero h); simp_all
      have hside : ∀ {T₁ T₂ : Set V} {x y : V} (ht' : K.IsSeparation T₁ T₂)
          (hcd' : T₁ ∩ T₂ = {c, d}) (hxy' : A ∩ B = {x, y})
          (hxT : x ∈ T₁ \ T₂) (hyT : y ∈ T₂ \ T₁)
          (r : (K.induce A).Walk ⟨x, (hxy'.symm ▸ Set.mem_insert x _).1⟩ ⟨c, hc1⟩),
          r.length < L → ∃ k f, IndPath K (A ∩ T₁) x c k f := by
        intro T₁ T₂ x y ht' hcd' hxy' hxT hyT r hr_lt
        have ⟨hx1, hx2⟩ : x ∈ A ∩ B := hxy'.symm ▸ Set.mem_insert x _
        have hy2 : y ∈ B := (hxy'.symm ▸ Set.mem_insert_of_mem x rfl).2
        have ⟨hcT1, hcT2⟩ : c ∈ T₁ ∩ T₂ := hcd'.symm ▸ Set.mem_insert c _
        have hcorner : K.IsSeparation (A ∩ T₁) (B ∪ T₂) :=
          ⟨by ext z; have h1 := Set.ext_iff.mp hsep.1 z
              have h2 := Set.ext_iff.mp ht'.1 z; simp at h1 h2 ⊢; tauto,
           fun a ⟨⟨ha1, haT1⟩, han⟩ b ⟨_, hbn⟩ hab ↦
            if hb1 : b ∈ A then
              ht'.2 ⟨haT1, han ∘ .inr⟩
                ⟨(ht'.1.symm ▸ Set.mem_univ b).resolve_left fun h ↦ hbn ⟨hb1, h⟩,
                 fun h ↦ hbn ⟨hb1, h⟩⟩ hab
            else hsep.2 ⟨ha1, han ∘ .inl⟩
              ⟨(hsep.1.symm ▸ Set.mem_univ b).resolve_left hb1, hb1⟩ hab⟩
        have hI' : (A ∩ T₁) ∩ (B ∪ T₂) = {x, c} := by
          ext z; have h1 := Set.ext_iff.mp hxy' z; have h2 := Set.ext_iff.mp hcd' z
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff] at h1 h2 ⊢; grind
        let G' := K.induce (A ∩ T₁)
        have hliftW : ∀ {a b : A} (w : (K.induce A).Walk a b) (ha : a.1 ∈ T₁ \ T₂),
            b.1 = c → ∃ w' : G'.Walk ⟨a.1, a.2, ha.1⟩ ⟨c, hc1, hcT1⟩,
              w'.length ≤ w.length := by
          intro a b w; induction w with
          | nil => intro ha hb; exact (ha.2 (hb.symm ▸ hcT2)).elim
          | @cons a m b ham w' ihw =>
            intro ha hb
            have hm1 : m.1 ∈ T₁ := by_contra fun h ↦
              ht'.2 ha ⟨(ht'.1.symm ▸ Set.mem_univ m.1).resolve_left h, h⟩ ham
            by_cases hm2 : m.1 ∈ T₂
            · have hmc : m.1 = c := ((Set.ext_iff.mp hcd' _).mp ⟨hm1, hm2⟩).resolve_right
                fun h ↦ hd_not1 (h ▸ m.2)
              exact ⟨Walk.cons
                (show G'.Adj ⟨a.1, a.2, ha.1⟩ ⟨c, hc1, hcT1⟩ from hmc ▸ ham) .nil, by simp⟩
            · obtain ⟨r', hr'⟩ := ihw ⟨hm1, hm2⟩ hb
              exact ⟨Walk.cons (show G'.Adj ⟨a.1, a.2, ha.1⟩ ⟨m.1, m.2, hm1⟩ from ham) r',
                by simp; omega⟩
        obtain ⟨w, hw⟩ := hliftW r hxT rfl
        exact ih w.length (by omega) (A ∩ T₁) (B ∪ T₂) hcorner
          ⟨y, .inl hy2, fun h ↦ hyT.2 h.2⟩ x c (fun h ↦ hc_s.2 (h ▸ hx2)) hI' w le_rfl
      obtain ⟨k₁, f₁, hf₁⟩ := hside ht.1 hcd hI hu_t hv_t q₁ (by omega)
      obtain ⟨k₂, f₂, hf₂⟩ := hside ht.1.symm (by rwa [Set.inter_comm])
        (by rwa [Set.pair_comm]) hv_t hu_t q₂.reverse (by rw [Walk.length_reverse]; omega)
      have hf₂' : IndPath K (A ∩ t.2) c v k₂ (f₂ ∘ Fin.rev) := by
        rcases hf₂ with ⟨hi, hr, h0, hk, ha⟩
        refine ⟨hi.comp Fin.rev_injective, by rwa [Set.range_comp, Fin.rev_surjective.range_eq,
          Set.image_univ], by simpa using hk, by simpa using h0, fun i j ↦ ?_⟩
        simp only [Function.comp_apply, ha, Fin.val_rev]; omega
      have hcov : A = (A ∩ t.1) ∪ (A ∩ t.2) := by
        rw [← Set.inter_union_distrib_left, ht.1.1, Set.inter_univ]
      have hI12 : (A ∩ t.1) ∩ (A ∩ t.2) = {c} := by
        ext z; have h1 := Set.ext_iff.mp hcd z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at h1 ⊢; grind
      have hno : ∀ x ∈ (A ∩ t.1) \ (A ∩ t.2),
          ∀ y ∈ (A ∩ t.2) \ (A ∩ t.1), ¬ K.Adj x y := fun x hx y hy ↦
        ht.1.2 ⟨hx.1.2, fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩ ⟨hy.1.2, fun h ↦ hy.2 ⟨hy.1.1, h⟩⟩
      have hk₂ : 0 < k₂ := Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact hc_s.2 ((hf₂'.2.2.1.symm.trans hf₂'.2.2.2.1) ▸ hv2)
      obtain ⟨hinj, hrng, hadj⟩ :=
        glue (m := k₁ + k₂ + 1) le_rfl hno hf₁ hf₂' (.inl ⟨rfl, hI12⟩)
      refine ⟨k₁ + k₂, gfun le_rfl f₁ (f₂ ∘ Fin.rev), hinj, hrng.trans hcov.symm,
        by simp [gfun, hf₁.2.2.1], ?_,
        fun i j ↦ by simpa [show ¬ (k₁ + k₂ + 1 = k₁ + k₂) by omega] using hadj i j⟩
      simp only [gfun, Fin.val_last, show ¬ (k₁ + k₂ ≤ k₁) by omega, ↓reduceDIte]
      exact (congrArg (f₂ ∘ Fin.rev) (Fin.ext (by simp))).trans hf₂'.2.2.2.1
    · have hA_eq : A = {u, v} := by
        ext z; exact ⟨fun hz ↦ by_contra fun hn ↦
          hAne ⟨z, hz, fun hb ↦ hn (hI ▸ ⟨hz, hb⟩)⟩, fun hz ↦ (hI.symm ▸ hz).1⟩
      have hKadj : K.Adj u v := adj_of_walk_pair huv (p.map ⟨Subtype.val, id⟩) fun z hz ↦ by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hz)
        exact hA_eq ▸ w.2
      refine ⟨1, fun i ↦ if i.1 = 0 then u else v,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [huv, huv.symm],
        by ext z; simp [hA_eq, Fin.exists_fin_two, eq_comm], rfl, rfl,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hKadj, hKadj.symm]⟩

theorem exists_sep_of_notMem_treeSetBag {G : SimpleGraph V} {N : Set (Set V × Set V)}
    (hN : G.IsNestedTreeSet N) (O : TreeSetVertex N) {x : V} (hx : x ∉ treeSetBag N O) :
    ∃ s ∈ O.1, x ∈ s.1 \ s.2 ∧ s.1 ∩ s.2 ⊆ treeSetBag N O := by
  classical
  rw [mem_treeSetBag_iff] at hx; push Not at hx
  obtain ⟨r, hrO, hx2⟩ := hx
  have hfin := O.2.2.2.2 x; let F := hfin.toFinset
  have hx1 : x ∈ r.1 := (show x ∈ r.1 ∪ r.2 from
    (hN.1 r (O.2.1 hrO)).1.1.symm ▸ Set.mem_univ x).resolve_right hx2
  obtain ⟨s, hsF, hmin⟩ := F.exists_min_image (fun r ↦ (F.filter (SepLe r ·)).card)
    ⟨r, hfin.mem_toFinset.mpr ⟨hrO, hx1, hx2⟩⟩
  obtain ⟨hsO, hxs⟩ := hfin.mem_toFinset.mp hsF
  refine ⟨s, hsO, hxs, fun z hz ↦ mem_treeSetBag_iff.mpr fun t htO ↦ ?_⟩
  rcases hN.2.2.1 s (O.2.1 hsO) t (O.2.1 htO) with h | h | h | h
  · have heq := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, h.trans hy.2⟩)
      (hmin t (hfin.mem_toFinset.mpr ⟨htO, h.1 hxs.1, fun h2 ↦ hxs.2 (h.2 h2)⟩))
    have hts : SepLe t s :=
      (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨hsF, SepLe.refl s⟩)).2
    rw [hts.antisymm h]; exact hz.2
  · exact h.1 hz.1
  · exact ((O.2.2.1 s (O.2.1 hsO)).mp hsO
      (O.2.2.2.1 s.swap (hN.2.1 s (O.2.1 hsO)) t htO h)).elim
  · exact h.1 hz.2

theorem isTutte2SepTorso_treeSetBag_nestedTwoSeps {H : SimpleGraph V} [H.LocallyFinite]
    (h2 : H.IsVertexConnected 2) (O : TreeSetVertex (nestedTwoSeps H)) :
    (H.subsetTorso (treeSetBag (nestedTwoSeps H) O)).IsTutte2SepTorso := by
  classical
  let N := nestedTwoSeps H
  have hN := isNestedTreeSet_nestedTwoSeps h2
  let X : Set V := treeSetBag N O
  let K : SimpleGraph X := H.subsetTorso X
  have htw : ∀ {T : Set V} (a b : X) (ha : a.1 ∉ T) (hb : b.1 ∉ T),
      (H.induce Tᶜ).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ →
      ∃ p : K.Walk a b, ∀ z ∈ p.support, z.1 ∉ T := fun {T} a b _ _ ⟨w⟩ ↦ by
    obtain ⟨p, hp⟩ := subsetTorso_walk_of_walk (S := X) (a := a) (b := b)
      (w.map ⟨Subtype.val, id⟩)
    exact ⟨p, fun z hz ↦ by
      obtain ⟨y, _, hyz⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hp z hz)
      exact (show y.1 = z.1 from hyz) ▸ y.2⟩
  by_cases hcard4 : 4 ≤ ENat.card X
  · have hK2 : K.IsVertexConnected 2 := isVertexConnected_iff.mpr
      ⟨by have := (by decide : (3 : ℕ∞) ≤ 4).trans hcard4; norm_num at this ⊢; exact this,
       fun {S} hS ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        obtain ⟨p, hp⟩ := htw (T := Subtype.val '' S) a b
          (fun ⟨_, hz, he⟩ ↦ ha (Subtype.ext he.symm ▸ hz))
          (fun ⟨_, hz, he⟩ ↦ hb (Subtype.ext he.symm ▸ hz))
          ((isVertexConnected_iff.mp h2).2
            (by rwa [Subtype.val_injective.injOn.encard_image]) _ _)
        exact ⟨p.induce Sᶜ fun z hz hzS ↦ hp z hz ⟨z, hzS, rfl⟩⟩⟩
    by_cases hK3 : K.IsVertexConnected 3
    · exact .inl hK3
    · have htwo_ne : (twoSeps K).Nonempty := by
        rw [isVertexConnected_iff] at hK3; push Not at hK3
        obtain ⟨S, hS_lt, hnot_pc⟩ := hK3 (by norm_num at hcard4 ⊢; exact hcard4)
        obtain ⟨a, b, hnr⟩ : ∃ a b, ¬ (K.induce Sᶜ).Reachable a b := by
          simpa [Preconnected] using hnot_pc
        let C : Set X := (K.componentComplMk a.2 : Set X)
        have hbC : b.1 ∉ C := fun h ↦ hnr (ConnectedComponent.exact h.2).symm
        refine ⟨(C ∪ S, Cᶜ),
          ⟨by ext z; simp; tauto, fun x ⟨_, hxC⟩ y ⟨hyC, hy⟩ hxy ↦ ?_⟩, ?_,
          ⟨a.1, .inl ⟨a.2, rfl⟩, fun h ↦ h ⟨a.2, rfl⟩⟩, ⟨b.1, hbC, fun h ↦ h.elim hbC b.2⟩⟩
        · have hx' : x ∈ C := not_not.mp hxC
          exact hyC ⟨fun h ↦ hy (.inr h), (ConnectedComponent.eq.mpr
            (show (K.induce Sᶜ).Adj ⟨x, hx'.1⟩ ⟨y, fun h ↦ hy (.inr h)⟩ from
              hxy).reachable.symm).trans hx'.2⟩
        · have : (C ∪ S) ∩ Cᶜ = S := by
            ext z; exact ⟨fun ⟨h, c⟩ ↦ h.resolve_left c, fun h ↦ ⟨.inr h, fun c ↦ c.1 h⟩⟩
          rw [this]; exact enat_le (n := 2) hS_lt
      have hempty : nestedTwoSeps K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun sK hsN ↦ by
        have hsK := hsN.1
        obtain ⟨u, v, huv, hI⟩ := twoSeps_inter_eq_pair hK2 hsK
        obtain ⟨y₀, hy₀⟩ := hsK.2.2.1; obtain ⟨y₁, hy₁⟩ := hsK.2.2.2
        have hy₀n : y₀ ∉ ({u, v} : Set X) := fun h ↦ hy₀.2 (hI.symm ▸ h).2
        have hy₁n : y₁ ∉ ({u, v} : Set X) := fun h ↦ hy₁.2 (hI.symm ▸ h).1
        have hnc : ∀ z : X, z ∉ ({u, v} : Set X) ↔ z.1 ∉ ({u.1, v.1} : Set V) := fun z ↦ by
          simp [Subtype.ext_iff]
        have hlift : ∀ {y : X} (hyn : y ∉ ({u, v} : Set X)) {z : X},
            z.1 ∈ (H.componentComplMk ((hnc y).mp hyn) : Set V) →
            z ∈ (K.componentComplMk hyn : Set X) := fun {y} hyn {z} hzC ↦ by
          obtain ⟨p, hp⟩ := htw y z ((hnc y).mp hyn) hzC.1 (ConnectedComponent.exact hzC.2.symm)
          exact ⟨(hnc z).mpr hzC.1, ConnectedComponent.eq.mpr
            (p.induce _ fun w hw ↦ (hnc w).mpr (hp w hw)).reachable.symm⟩
        have hM₀ := comp_sub hsK.1 hI hy₀
        have hM₁ := comp_sub hsK.1.symm (Set.inter_comm _ _ ▸ hI) hy₁
        let C₀ := H.componentComplMk ((hnc y₀).mp hy₀n)
        let C₁ := H.componentComplMk ((hnc y₁).mp hy₁n)
        have hcs : componentSep C₀ ∈ twoSeps H := componentSep_mem_twoSeps C₀ C₁ fun heq ↦ by
          have hy₀C₁ : y₀.1 ∈ (C₁ : Set V) := heq.symm ▸ ⟨(hnc y₀).mp hy₀n, rfl⟩
          exact (hM₁ (hlift hy₁n hy₀C₁)).2 hy₀.1
        have hcs_notN : componentSep C₀ ∉ N := fun hmemN ↦ by
          rcases hN.bag_subset_or_subset O hmemN with h1 | h2'
          · rcases h1 y₁.2 with h | h
            · exact (hM₀ (hlift hy₀n h)).2 hy₁.1
            · exact (hnc y₁).mp hy₁n h
          · exact h2' y₀.2 ⟨(hnc y₀).mp hy₀n, rfl⟩
        obtain ⟨t₀, ht₀, hcross⟩ : ∃ t ∈ twoSeps H, ¬ SepNested (componentSep C₀) t := by
          by_contra h; push Not at h; exact hcs_notN ⟨hcs, h⟩
        obtain ⟨-, hopp, -, -, -, -, -, -⟩ := crossing_componentSep_structure h2
          (Subtype.coe_ne_coe.mpr huv) C₀ hcs ht₀ hcross
        obtain ⟨t, ht, hu_t, hv_t⟩ : ∃ t ∈ twoSeps H,
            u.1 ∈ t.1 \ t.2 ∧ v.1 ∈ t.2 \ t.1 :=
          hopp.elim (fun ⟨hu, hv⟩ ↦ ⟨t₀, ht₀, hu, hv⟩)
            fun ⟨hv, hu⟩ ↦ ⟨t₀.swap, twoSeps_swap ht₀, hu, hv⟩
        have hmemX : ∀ z ∈ t.1 ∩ t.2, z ∈ X := fun z hz ↦ by
          by_contra hzX
          obtain ⟨r, hrO, hzr, -⟩ := exists_sep_of_notMem_treeSetBag hN O hzX
          have hXr : X ⊆ r.2 := fun w hw ↦ mem_treeSetBag_iff.mp hw r hrO
          rcases (O.2.1 hrO).2 t ht with h | h | h | h
          · exact hzr.2 (h.2 hz.2)
          · exact hzr.2 (h.2 hz.1)
          · exact hv_t.2 (h.1 (hXr v.2))
          · exact hu_t.2 (h.1 (hXr u.2))
        let tK : Set X × Set X := (Subtype.val ⁻¹' t.1, Subtype.val ⁻¹' t.2)
        have htK : tK ∈ twoSeps K := by
          refine ⟨⟨by ext z; simpa [tK] using
            show z.1 ∈ t.1 ∪ t.2 from ht.1.1.symm ▸ Set.mem_univ z.1, ?_⟩, ?_,
            ⟨u, hu_t⟩, ⟨v, hv_t⟩⟩
          · rintro a ⟨ha1, ha2⟩ b ⟨hb2, hb1⟩ hadj
            rcases hadj.2 with h | ⟨x, y, hax, hby, ⟨q⟩⟩
            · exact ht.1.2 ⟨ha1, ha2⟩ ⟨hb2, hb1⟩ h
            · let wf : H.Walk a.1 b.1 :=
                Walk.cons hax ((q.map ⟨Subtype.val, id⟩).append (Walk.cons hby.symm .nil))
              obtain ⟨z, hzs, hzI⟩ := ht.1.exists_mem_inter_of_walk ha1 hb2 wf
              rcases List.mem_cons.mp hzs with rfl | h1
              · exact ha2 hzI.2
              · rcases (Walk.mem_support_append_iff _ _).mp h1 with h2 | h2
                · obtain ⟨w, _, hw⟩ := List.mem_map.mp (Walk.support_map _ q ▸ h2)
                  exact (show w.1 = z from hw) ▸ w.2 <| hmemX _ hzI
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact y.2 (hmemX _ hzI)
                  · cases List.mem_singleton.mp h3; exact hb1 hzI.1
          · rw [← Subtype.val_injective.injOn.encard_image]
            exact (Set.encard_le_encard (show Subtype.val '' (tK.1 ∩ tK.2) ⊆ t.1 ∩ t.2 from
              fun _ ⟨z, hz, h⟩ ↦ h ▸ hz)).trans ht.2.1
        have hu_sK : u ∈ sK.1 ∩ sK.2 := hI.symm ▸ Set.mem_insert u _
        have hv_sK : v ∈ sK.1 ∩ sK.2 := hI.symm ▸ Set.mem_insert_of_mem u rfl
        rcases hsN.2 tK htK with h | h | h | h
        · exact hv_t.2 (h.1 hv_sK.1)
        · exact hu_t.2 (h.1 hu_sK.1)
        · exact hv_t.2 (h.1 hv_sK.2)
        · exact hu_t.2 (h.1 hu_sK.2)
      obtain ⟨s, hs⟩ := htwo_ne
      obtain ⟨u, v, huv, hI⟩ := twoSeps_inter_eq_pair hK2 hs
      obtain ⟨-, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := isTightSeparation_of_mem_twoSeps hK2 hs
      have hpath : ∀ {A B S : Set X} {a b : X} (hsep : K.IsSeparation A B)
          (hAB : A ∩ B = {a, b}), a ≠ b → (A \ B).Nonempty → (B \ A).Nonempty →
          ∀ (C : K.ComponentCompl S), (C : Set X) ⊆ A \ B →
          (∀ x ∈ A ∩ B, ∃ w ∈ C, K.Adj x w) → ∃ k f, 2 ≤ k ∧ IndPath K A a b k f := by
        intro A B S a b hsep hAB hab hAne hBne C hC hn
        have ha : a ∈ A ∩ B := hAB.symm ▸ Set.mem_insert a _
        have hb : b ∈ A ∩ B := hAB.symm ▸ Set.mem_insert_of_mem a rfl
        obtain ⟨wa, hwa, hawa⟩ := hn a ha; obtain ⟨wb, hwb, hbwb⟩ := hn b hb
        obtain ⟨q⟩ := ConnectedComponent.exact (hwa.2.trans hwb.2.symm)
        let q' := (q.map (⟨Subtype.val, id⟩ : K.induce Sᶜ →g K)).induce A fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hz)
          exact (hC ⟨x.2, (ConnectedComponent.eq.mpr
            (q.reachable_of_mem_support q.start_mem_support hx).symm).trans hwa.2⟩).1
        let p : (K.induce A).Walk ⟨a, ha.1⟩ ⟨b, hb.1⟩ :=
          Walk.cons (show (K.induce A).Adj ⟨a, ha.1⟩ ⟨wa, (hC hwa).1⟩ from hawa)
            (q'.append (Walk.cons
              (show (K.induce A).Adj ⟨wb, (hC hwb).1⟩ ⟨b, hb.1⟩ from hbwb.symm) .nil))
        obtain ⟨k, f, hf⟩ := indPath hK2 hempty p.length A B hsep hBne a b hab hAB p le_rfl
        obtain ⟨z, hzA, hzB⟩ := hAne; obtain ⟨i, rfl⟩ := hf.2.1.symm ▸ hzA
        have h1 : i.1 ≠ 0 := fun h ↦ hzB ((Set.ext_iff.mp hAB _).mpr
          (.inl (by rw [show i = 0 from Fin.ext h, hf.2.2.1]))).2
        have h2' : i.1 ≠ k := fun h ↦ hzB ((Set.ext_iff.mp hAB _).mpr
          (.inr (by rw [show i = Fin.last k from Fin.ext h, hf.2.2.2.1]; rfl))).2
        exact ⟨k, f, by omega, hf⟩
      obtain ⟨k₁, f₁, hk₁, hf₁⟩ := hpath hs.1 hI huv hs.2.2.1 hs.2.2.2 C₁ hC₁ hn₁
      obtain ⟨k₂, f₂, hk₂, hf₂⟩ := hpath hs.1.symm (by rw [Set.inter_comm, hI, Set.pair_comm])
        huv.symm hs.2.2.2 hs.2.2.1 C₂ hC₂ (fun x hx ↦ hn₂ x (Set.inter_comm _ _ ▸ hx))
      obtain ⟨hinj, hrng, hadj⟩ :=
        glue (Nat.le_succ _) hs.1.2 hf₁ hf₂ (.inr ⟨rfl, rfl, hk₁, hk₂, hI⟩)
      have hsub : ∀ a b : Fin (k₁ + k₂), (a - b).1 = 1 ↔
          b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 = k₁ + k₂ - 1) := fun a b ↦ by
        rw [Fin.val_sub]; by_cases h : b.1 ≤ a.1
        · rw [show k₁ + k₂ - b.1 + a.1 = k₁ + k₂ + (a.1 - b.1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hbij : Function.Bijective (gfun (Nat.le_succ _) f₁ f₂) :=
        ⟨hinj, Set.range_eq_univ.mp (hrng.trans hs.1.1)⟩
      let iso : cycleGraph (k₁ + k₂) ≃g K :=
        ⟨Equiv.ofBijective _ hbij, fun {i j} ↦ by
          rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hadj i j, cycleGraph_adj',
            hsub i j, hsub j i]; simp only [true_and]; tauto⟩
      exact .inr (.inl ⟨k₁ + k₂, by omega, ⟨iso.symm⟩⟩)
  · have hle3 : ENat.card X ≤ 3 := enat_le (n := 3) (not_le.mp hcard4)
    have _ : Finite X := ENat.card_lt_top.mp (hle3.trans_lt (ENat.natCast_lt_top 3))
    have hn3 : Nat.card X ≤ 3 := by
      rw [ENat.card_eq_coe_natCard] at hle3; exact_mod_cast hle3
    have hadj : ∀ a b : X, K.Adj a b ↔ a ≠ b := fun a b ↦ ⟨Adj.ne, fun hab ↦ by
      let S : Set V := X \ {a.1, b.1}
      have hXeq : insert a.1 (insert b.1 S) = X := by
        ext z; have := a.2; have := b.2; simp only [S, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]; grind
      have hS_lt : S.encard < 2 := by_contra fun h ↦ by
        have h1 : (2 : ℕ∞) + 2 ≤ X.encard := by
          rw [← hXeq, Set.encard_insert_of_notMem (by simp [S, Subtype.coe_ne_coe.mpr hab]),
            Set.encard_insert_of_notMem (by simp [S]), add_assoc]
          exact add_le_add (not_lt.mp h) (by norm_num)
        have := h1.trans (ENat.card_coe_set_eq X ▸ hle3); norm_num at this
      obtain ⟨p, hpS⟩ := htw (T := S) a b (by simp [S]) (by simp [S])
        ((isVertexConnected_iff.mp h2).2 hS_lt _ _)
      exact adj_of_walk_pair hab p fun z hz ↦ by
        have h := hpS z hz; simp only [S, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at h
        have := z.2; exact (by tauto : z.1 = a.1 ∨ z.1 = b.1).imp Subtype.ext Subtype.ext⟩
    let e := Finite.equivFinOfCardEq (show Nat.card X = Nat.card X from rfl)
    let iso : K ≃g completeGraph (Fin (Nat.card X)) :=
      ⟨e, fun {a b} ↦ by rw [hadj]; exact e.injective.ne_iff⟩
    exact iso.symm.isTutte2SepTorso_iff.mp (isTutte2SepTorso_completeGraph_of_le_three hn3)

end SimpleGraph
