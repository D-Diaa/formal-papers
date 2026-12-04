module

public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk
public import PaperLib.Topology.SurfaceMappingClass.PolygonGluing
public import PaperLib.Topology.SurfaceMappingClass.PolygonModels
public import PaperLib.Topology.SurfaceMappingClass.PolygonMoebius
public import PaperLib.Topology.SurfaceMappingClass.PolygonSurgery
public import PaperLib.Topology.Surface.EulerGenus

/-!
# Classification of Polygonal Surface Quotients via Cut-and-Paste Normalization

This module proves the classification of closed polygonal surface quotients `PolygonQuotient w`
(`IsSurfaceWord w`) into standard normal forms by elementary cut-and-paste operations:

- `Homeomorph.MappingClassGroup.polygonQuotient_normalForm`: every `PolygonQuotient w` with
  `IsSurfaceWord w` is homeomorphic to `PolygonQuotient sphereWord`, to
  `PolygonQuotient (orientableWord g)` for some `g ≥ 1`, or to
  `PolygonQuotient (crosscapWord k)` for some `k ≥ 1`.
- `Homeomorph.MappingClassGroup.polygonQuotient_orientable_of_homologicalOrientation`: combining
  the normal-form classification with the open Möbius strip obstruction from `PolygonMoebius`, any
  oriented Hausdorff topological 2-manifold homeomorphic to `PolygonQuotient w` is homeomorphic to
  `PolygonQuotient sphereWord` or `PolygonQuotient (orientableWord g)` (`g ≥ 1`).
- `polygonQuotient_orientable_of_homologicalOrientation_of_surfaceGenus_pos`: if in addition
  `0 < TauCeti.surfaceGenus S`, the sphere case is ruled out, yielding
  `∃ g ≥ 1, Nonempty (S ≃ₜ PolygonQuotient (orientableWord g))`.
-/

public section

namespace Homeomorph.MappingClassGroup

/-! ### 1. Equivalence of Surface Words, Freshness, and Pairing Combinatorics -/

private abbrev WordEquiv (u v : List (ℕ × Bool)) : Prop :=
  Nonempty (PolygonQuotient u ≃ₜ PolygonQuotient v)

private lemma wordEquiv_refl (w : List (ℕ × Bool)) : WordEquiv w w :=
  ⟨Homeomorph.refl _⟩

private lemma wordEquiv_trans {u v w : List (ℕ × Bool)}
    (h1 : WordEquiv u v) (h2 : WordEquiv v w) : WordEquiv u w := by
  rcases h1 with ⟨e1⟩; rcases h2 with ⟨e2⟩; exact ⟨e1.trans e2⟩

private lemma wordEquiv_cast {u u' v v' : List (ℕ × Bool)}
    (h : WordEquiv u v) (hu : u = u') (hv : v = v') : WordEquiv u' v' := by
  subst hu; subst hv; exact h

private lemma wordEquiv_step {u v v' w : List (ℕ × Bool)}
    (h1 : WordEquiv u v) (h2 : WordEquiv v' w) (h : v = v') : WordEquiv u w := by
  subst h; exact wordEquiv_trans h1 h2

private lemma wordEquiv_rotate (u v : List (ℕ × Bool)) : WordEquiv (u ++ v) (v ++ u) :=
  ⟨polygonQuotientRotateHomeomorph u v⟩

private lemma wordEquiv_flipLabel (w : List (ℕ × Bool)) (a : ℕ) :
    WordEquiv w (w.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) :=
  ⟨polygonQuotientFlipLabelHomeomorph w a⟩

private lemma wordEquiv_mapLabel (w : List (ℕ × Bool)) (σ : ℕ → ℕ)
    (hσ : ∀ p ∈ w, ∀ q ∈ w, σ p.1 = σ q.1 → p.1 = q.1) :
    WordEquiv w (w.map fun p ↦ (σ p.1, p.2)) :=
  ⟨polygonQuotientMapLabelHomeomorph w σ hσ⟩

private def FreshIn (k : ℕ) (L : List (ℕ × Bool)) : Prop :=
  ∀ p ∈ L, p.1 ≠ k

private lemma wordEquiv_cancel {A : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    (hA : A ≠ []) (ha : FreshIn a A) : WordEquiv ([(a, s), (a, !s)] ++ A) A :=
  wordEquiv_trans (wordEquiv_rotate [(a, s), (a, !s)] A) (polygonQuotient_cancel_pair hA ha)

private lemma wordEquiv_cutPaste_twisted {A B : List (ℕ × Bool)} {a c : ℕ} {s : Bool}
    (hac : c ≠ a) (ha : FreshIn a (A ++ B)) (hc : FreshIn c (A ++ B)) :
    WordEquiv ([(a, s)] ++ A ++ [(a, s)] ++ B) ([(c, true), (c, true)] ++ invertWord A ++ B) :=
  polygonQuotient_cutPaste_twisted hac ha hc

private lemma wordEquiv_cutPaste_general_untwisted {P₁ P₂ Q₁ Q₂ : List (ℕ × Bool)} {a c : ℕ}
    {s : Bool} (hac : c ≠ a) (ha : FreshIn a (P₁ ++ P₂ ++ Q₁ ++ Q₂))
    (hc : FreshIn c (P₁ ++ P₂ ++ Q₁ ++ Q₂)) :
    WordEquiv (P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, !s)] ++ Q₂)
      (P₂ ++ [(c, false)] ++ P₁ ++ Q₂ ++ [(c, true)] ++ Q₁) :=
  polygonQuotient_cutPaste_general_untwisted hac ha hc

private lemma wordEquiv_cutPaste_general_twisted {P₁ P₂ Q₁ Q₂ : List (ℕ × Bool)} {a c : ℕ}
    {s : Bool} (hac : c ≠ a) (ha : FreshIn a (P₁ ++ P₂ ++ Q₁ ++ Q₂))
    (hc : FreshIn c (P₁ ++ P₂ ++ Q₁ ++ Q₂)) :
    WordEquiv (P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, s)] ++ Q₂)
      (invertWord P₁ ++ [(c, true)] ++ invertWord P₂ ++ Q₂ ++ [(c, true)] ++ Q₁) :=
  polygonQuotient_cutPaste_general_twisted hac ha hc

private lemma count_zero_of_freshIn {k : ℕ} {L : List (ℕ × Bool)} (h : FreshIn k L) :
    L.count (k, true) + L.count (k, false) = 0 :=
  labelCount_eq_zero_iff.mpr h

private lemma freshIn_nil_iff (k : ℕ) : FreshIn k [] ↔ True :=
  iff_true_intro fun _ h ↦ (List.not_mem_nil h).elim

private lemma freshIn_cons (k : ℕ) (p : ℕ × Bool) (L : List (ℕ × Bool)) :
    FreshIn k (p :: L) ↔ p.1 ≠ k ∧ FreshIn k L := by
  simp only [FreshIn, List.mem_cons, forall_eq_or_imp]

private lemma freshIn_append (k : ℕ) (L₁ L₂ : List (ℕ × Bool)) :
    FreshIn k (L₁ ++ L₂) ↔ FreshIn k L₁ ∧ FreshIn k L₂ := by
  simp only [FreshIn, List.mem_append, or_imp, forall_and]

private lemma freshIn_invertWord (k : ℕ) (L : List (ℕ × Bool)) :
    FreshIn k (invertWord L) ↔ FreshIn k L := by
  simp only [FreshIn, invertWord_def, List.mem_map, List.mem_reverse]
  exact ⟨fun h p hp ↦ h (p.1, !p.2) ⟨p, hp, rfl⟩, fun h _ ⟨q, hq, hEq⟩ ↦ hEq ▸ h q hq⟩

private lemma map_flip_eq_of_freshIn {L : List (ℕ × Bool)} {k : ℕ} (h : FreshIn k L) :
    (L.map fun p ↦ if p.1 = k then (p.1, !p.2) else p) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [freshIn_cons] at h; simp [h.1, ih h.2]

private lemma map_ite_eq_of_freshIn {L : List (ℕ × Bool)} {k d : ℕ} (h : FreshIn k L) :
    (L.map fun p ↦ (if p.1 = k then d else p.1, p.2)) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [freshIn_cons] at h; simp [h.1, ih h.2]

private def freshLabel (w : List (ℕ × Bool)) : ℕ :=
  (w.map Prod.fst).foldr max 0 + 1

private lemma lt_freshLabel {w : List (ℕ × Bool)} {p : ℕ × Bool} (hp : p ∈ w) :
    p.1 < freshLabel w := by
  have hle : ∀ L : List ℕ, ∀ x ∈ L, x ≤ L.foldr max 0 := by
    intro L; induction L with
    | nil => intro _ hx; cases hx
    | cons h t ih =>
      intro x hx; simp only [List.mem_cons] at hx; simp only [List.foldr_cons]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  have := hle (w.map Prod.fst) p.1 (List.mem_map_of_mem hp)
  dsimp only [freshLabel]; omega

private lemma freshIn_of_ge_freshLabel {w : List (ℕ × Bool)} {c : ℕ} (hc : freshLabel w ≤ c) :
    FreshIn c w := fun _ hp ↦ by have := lt_freshLabel hp; omega

private def IsPairingList (w : List (ℕ × Bool)) : Prop :=
  ∀ a : ℕ, w.count (a, true) + w.count (a, false) = 0 ∨
    w.count (a, true) + w.count (a, false) = 2

private def IsUntwisted (w : List (ℕ × Bool)) : Prop :=
  ∀ a : ℕ, w.count (a, true) = w.count (a, false)

private lemma count_label_append (u v : List (ℕ × Bool)) (a : ℕ) :
    (u ++ v).count (a, true) + (u ++ v).count (a, false) =
      (u.count (a, true) + u.count (a, false)) + (v.count (a, true) + v.count (a, false)) := by
  simp only [List.count_append]; omega

private lemma count_singleton_same (a : ℕ) (s : Bool) :
    ([(a, s)] : List (ℕ × Bool)).count (a, true) +
      ([(a, s)] : List (ℕ × Bool)).count (a, false) = 1 := by
  cases s <;> simp

private lemma count_singleton_ne {a b : ℕ} (h : b ≠ a) (s : Bool) :
    ([(b, s)] : List (ℕ × Bool)).count (a, true) +
      ([(b, s)] : List (ℕ × Bool)).count (a, false) = 0 := by
  cases s <;> simp [h]

private lemma count_singleton_flip (a b : ℕ) (s : Bool) :
    ([(a, !s)] : List (ℕ × Bool)).count (b, true) +
      ([(a, !s)] : List (ℕ × Bool)).count (b, false) =
    ([(a, s)] : List (ℕ × Bool)).count (b, true) +
      ([(a, s)] : List (ℕ × Bool)).count (b, false) := by
  by_cases h : a = b <;> cases s <;> simp [h]

private lemma mem_fst_iff_count_pos {w : List (ℕ × Bool)} {a : ℕ} :
    (∃ p ∈ w, p.1 = a) ↔ 0 < w.count (a, true) + w.count (a, false) := by
  constructor
  · rintro ⟨⟨b, s⟩, hp, rfl⟩
    cases s
    · have : 0 < w.count (b, false) := List.count_pos_iff.mpr hp; dsimp only; omega
    · have : 0 < w.count (b, true) := List.count_pos_iff.mpr hp; dsimp only; omega
  · intro h
    by_cases ht : 0 < w.count (a, true)
    · exact ⟨(a, true), List.count_pos_iff.mp ht, rfl⟩
    · exact ⟨(a, false), List.count_pos_iff.mp (by omega), rfl⟩

private lemma count_label_eq_two_of_mem {w : List (ℕ × Bool)} (hw : IsPairingList w)
    {p : ℕ × Bool} (hp : p ∈ w) : w.count (p.1, true) + w.count (p.1, false) = 2 := by
  have hpos : 0 < w.count (p.1, true) + w.count (p.1, false) :=
    mem_fst_iff_count_pos.mp ⟨p, hp, rfl⟩
  rcases hw p.1 with h0 | h2
  · omega
  · exact h2

private lemma split_label_of_pairing {w : List (ℕ × Bool)} (hw : IsPairingList w)
    {a : ℕ} (hmem : ∃ p ∈ w, p.1 = a) :
    ∃ P M Q s₁ s₂, w = P ++ [(a, s₁)] ++ M ++ [(a, s₂)] ++ Q ∧
      FreshIn a (P ++ M ++ Q) ∧
      (s₁ = s₂ ↔ w.count (a, true) ≠ w.count (a, false)) := by
  rcases hmem with ⟨⟨b, s⟩, hp, rfl⟩
  obtain ⟨P, rest, rfl⟩ := List.append_of_mem hp
  have hcnt : (P ++ (b, s) :: rest).count (b, true) +
      (P ++ (b, s) :: rest).count (b, false) = 2 := count_label_eq_two_of_mem hw hp
  have hrest_cnt : (P ++ rest).count (b, true) + (P ++ rest).count (b, false) = 1 := by
    have : P ++ (b, s) :: rest = P ++ [(b, s)] ++ rest := by simp
    rw [this, count_label_append, count_label_append, count_singleton_same] at hcnt
    rw [count_label_append]; omega
  obtain ⟨⟨c, s'⟩, hmem', hc⟩ := (@mem_fst_iff_count_pos (P ++ rest) b).mpr (by omega)
  dsimp only at hc; subst hc
  have hfinish : ∀ (A B C : List (ℕ × Bool)) (u v : Bool),
      P ++ (c, s) :: rest = A ++ [(c, u)] ++ B ++ [(c, v)] ++ C →
      (A ++ B ++ C).count (c, true) + (A ++ B ++ C).count (c, false) = 0 →
      ∃ P' M' Q' s₁ s₂, P ++ (c, s) :: rest = P' ++ [(c, s₁)] ++ M' ++ [(c, s₂)] ++ Q' ∧
        FreshIn c (P' ++ M' ++ Q') ∧
        (s₁ = s₂ ↔ (P ++ (c, s) :: rest).count (c, true) ≠
          (P ++ (c, s) :: rest).count (c, false)) := by
    intro A B C u v heq hzero
    refine ⟨A, B, C, u, v, heq, labelCount_eq_zero_iff.mp hzero, ?_⟩
    rw [heq]
    have hAt : A.count (c, true) = 0 := by simp only [List.count_append] at hzero; omega
    have hAf : A.count (c, false) = 0 := by simp only [List.count_append] at hzero; omega
    have hBt : B.count (c, true) = 0 := by simp only [List.count_append] at hzero; omega
    have hBf : B.count (c, false) = 0 := by simp only [List.count_append] at hzero; omega
    have hCt : C.count (c, true) = 0 := by simp only [List.count_append] at hzero; omega
    have hCf : C.count (c, false) = 0 := by simp only [List.count_append] at hzero; omega
    simp only [List.count_append, hAt, hAf, hBt, hBf, hCt, hCf]
    cases u <;> cases v <;> simp
  rcases List.mem_append.mp hmem' with hP | hR
  · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hP
    apply hfinish P₁ P₂ rest s' s (by simp [List.append_assoc])
    have heq : P₁ ++ (c, s') :: P₂ ++ rest = P₁ ++ [(c, s')] ++ P₂ ++ rest := by simp
    rw [heq] at hrest_cnt
    simp only [count_label_append, count_singleton_same] at hrest_cnt ⊢; omega
  · obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hR
    apply hfinish P R₁ R₂ s s' (by simp [List.append_assoc])
    have heq : P ++ (R₁ ++ (c, s') :: R₂) = P ++ R₁ ++ [(c, s')] ++ R₂ := by
      simp [List.append_assoc]
    rw [heq] at hrest_cnt
    simp only [count_label_append, count_singleton_same] at hrest_cnt ⊢; omega

private lemma exists_twisted_split {w : List (ℕ × Bool)} (hw : IsPairingList w)
    (hnt : ¬ IsUntwisted w) :
    ∃ P M Q a s, w = P ++ [(a, s)] ++ M ++ [(a, s)] ++ Q ∧ FreshIn a (P ++ M ++ Q) := by
  have hex : ∃ a, w.count (a, true) ≠ w.count (a, false) := by
    by_contra h; exact hnt fun a ↦ by_contra fun hne ↦ h ⟨a, hne⟩
  rcases hex with ⟨a, hne⟩
  obtain ⟨P, M, Q, s₁, s₂, heq, hfresh, hiff⟩ :=
    split_label_of_pairing hw ((@mem_fst_iff_count_pos w a).mpr (by omega))
  have hs : s₁ = s₂ := hiff.mpr hne
  subst hs; exact ⟨P, M, Q, a, s₁, heq, hfresh⟩

private lemma pigeonhole_linked_pair {R : List (ℕ × Bool)}
    (hR : IsPairingList R) (hu : IsUntwisted R) (hne : R ≠ [])
    (hnoadj : ∀ P Q a s, R ≠ P ++ [(a, s), (a, !s)] ++ Q) :
    ∃ R₀ R₁ R₂ R₃ R₄ a b s t, a ≠ b ∧
      R = R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄ ∧
      FreshIn a (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄) ∧ FreshIn b (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄) := by
  classical
  let Gap : ℕ → Prop := fun m ↦
    ∃ A M B a s, R = A ++ [(a, s)] ++ M ++ [(a, !s)] ++ B ∧
      FreshIn a (A ++ M ++ B) ∧ M.length = m
  have hex : ∃ m, Gap m := by
    cases h : R with
    | nil => exact (hne h).elim
    | cons hd tl =>
      obtain ⟨A, M, B, s₁, s₂, heq, hfresh, hiff⟩ :=
        split_label_of_pairing hR ⟨hd, by simp [h], rfl⟩
      have hne_s : s₁ ≠ s₂ := fun hs ↦ hiff.mp hs (hu hd.1)
      have hs2 : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp_all
      subst hs2
      exact ⟨M.length, A, M, B, hd.1, s₁, heq, hfresh, rfl⟩
  let m := Nat.find hex
  obtain ⟨A, M, B, a, s, hReq, hfa, hMlen⟩ := Nat.find_spec hex
  have hMlen' : M.length = m := hMlen
  have hmin : ∀ k < m, ¬ Gap k := fun k hk ↦ Nat.find_min hex hk
  cases hM : M with
  | nil =>
    exfalso; apply hnoadj A B a s
    simpa [hM, List.append_assoc] using hReq
  | cons bt Mtail =>
    rcases bt with ⟨b, t⟩
    have hb_ne_a : b ≠ a := hfa (b, t) (by simp [hM])
    have hb_mem : (b, t) ∈ R := by rw [hReq, hM]; simp
    have hb_cnt : R.count (b, true) + R.count (b, false) = 2 := count_label_eq_two_of_mem hR hb_mem
    have hb_eq : R.count (b, true) = R.count (b, false) := hu b
    have hb_inv_pos : 0 < R.count (b, !t) := by
      cases t <;> simp only [Bool.not_true, Bool.not_false] <;> omega
    have hb_inv_mem : (b, !t) ∈ R := List.count_pos_iff.mp hb_inv_pos
    have hnot_tail : (b, !t) ∉ Mtail := by
      intro hmem
      obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hmem
      have hReq' :
          R = (A ++ [(a, s)]) ++ [(b, t)] ++ M₁ ++ [(b, !t)] ++ (M₂ ++ [(a, !s)] ++ B) := by
        rw [hReq, hM]; simp [List.append_assoc]
      have hfb : FreshIn b ((A ++ [(a, s)]) ++ M₁ ++ (M₂ ++ [(a, !s)] ++ B)) := by
        rw [FreshIn, ← labelCount_eq_zero_iff]
        have htot := hb_cnt; rw [hReq'] at htot
        simp only [count_label_append, count_singleton_same] at htot ⊢; omega
      have hlt : M₁.length < m := by
        rw [← hMlen', hM]; simp only [List.length_cons, List.length_append]; omega
      exact hmin M₁.length hlt ⟨A ++ [(a, s)], M₁, M₂ ++ [(a, !s)] ++ B, b, t, hReq', hfb, rfl⟩
    have hmem_AB : (b, !t) ∈ A ∨ (b, !t) ∈ B := by
      rw [hReq, hM] at hb_inv_mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb_inv_mem
      rcases hb_inv_mem with (((hA | h1) | (h2 | h3)) | h4) | hB
      · exact Or.inl hA
      · exact (hb_ne_a (congrArg Prod.fst h1)).elim
      · have htn := congrArg Prod.snd h2; cases t <;> simp at htn
      · exact (hnot_tail h3).elim
      · exact (hb_ne_a (congrArg Prod.fst h4)).elim
      · exact Or.inr hB
    rcases hmem_AB with hA | hB
    · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hA
      have hReq' : R = A₁ ++ [(b, !t)] ++ A₂ ++ [(a, s)] ++ [] ++ [(b, !(!t))] ++
          Mtail ++ [(a, !s)] ++ B := by rw [hReq, hM]; simp [List.append_assoc]
      have hfb : FreshIn b (A₁ ++ A₂ ++ [] ++ Mtail ++ B) := by
        rw [FreshIn, ← labelCount_eq_zero_iff]
        have htot := hb_cnt; rw [hReq'] at htot
        simp only [count_label_append, count_singleton_same,
          count_singleton_ne hb_ne_a.symm] at htot ⊢
        omega
      have hfa' : FreshIn a (A₁ ++ A₂ ++ [] ++ Mtail ++ B) := by
        rw [hM] at hfa
        simp only [freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at hfa ⊢
        exact ⟨⟨⟨hfa.1.1.1, hfa.1.1.2.2⟩, hfa.1.2.2⟩, hfa.2⟩
      exact ⟨A₁, A₂, [], Mtail, B, b, a, !t, s, hb_ne_a, hReq', hfb, hfa'⟩
    · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hB
      have hReq' : R = A ++ [(a, s)] ++ [] ++ [(b, t)] ++ Mtail ++ [(a, !s)] ++
          B₁ ++ [(b, !t)] ++ B₂ := by rw [hReq, hM]; simp [List.append_assoc]
      have hfb : FreshIn b (A ++ [] ++ Mtail ++ B₁ ++ B₂) := by
        rw [FreshIn, ← labelCount_eq_zero_iff]
        have htot := hb_cnt; rw [hReq'] at htot
        simp only [count_label_append, count_singleton_same,
          count_singleton_ne hb_ne_a.symm] at htot ⊢
        omega
      have hfa' : FreshIn a (A ++ [] ++ Mtail ++ B₁ ++ B₂) := by
        rw [hM] at hfa
        simp only [freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at hfa ⊢
        exact ⟨⟨⟨hfa.1.1, hfa.1.2.2⟩, hfa.2.1⟩, hfa.2.2.2⟩
      exact ⟨A, [], Mtail, B₁, B₂, a, b, s, t, hb_ne_a.symm, hReq', hfa', hfb⟩

/-! ### 2. Canonical Prefixes, Relabeling, and Sliding Lemmas -/

private def crosscapFrom (cs : List ℕ) : List (ℕ × Bool) :=
  cs.flatMap fun c ↦ [(c, true), (c, true)]

private def handleFrom (hs : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  hs.flatMap fun ab ↦ [(ab.1, true), (ab.2, true), (ab.1, false), (ab.2, false)]

private lemma mem_crosscapFrom {cs : List ℕ} {p : ℕ × Bool} :
    p ∈ crosscapFrom cs ↔ p.1 ∈ cs ∧ p.2 = true := by
  simp only [crosscapFrom, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_self]
  exact ⟨fun ⟨c, hc, hEq⟩ ↦ hEq ▸ ⟨hc, rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, Prod.ext rfl h2⟩⟩

private lemma freshIn_crosscapFrom {cs : List ℕ} {k : ℕ} :
    FreshIn k (crosscapFrom cs) ↔ k ∉ cs := by
  simp only [FreshIn, mem_crosscapFrom]
  exact ⟨fun h hk ↦ h (k, true) ⟨hk, rfl⟩ rfl, fun h p ⟨hp, _⟩ hpk ↦ h (hpk ▸ hp)⟩

private lemma freshIn_handleFrom {hs : List (ℕ × ℕ)} {k : ℕ} :
    FreshIn k (handleFrom hs) ↔ k ∉ hs.flatMap fun ab ↦ [ab.1, ab.2] := by
  simp only [FreshIn, handleFrom, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro h ⟨ab, hab, rfl | rfl⟩
    · exact h (ab.1, true) ⟨ab, hab, Or.inl rfl⟩ rfl
    · exact h (ab.2, true) ⟨ab, hab, Or.inr (Or.inl rfl)⟩ rfl
  · rintro h p ⟨ab, hab, rfl | rfl | rfl | rfl⟩ hpk
    · exact h ⟨ab, hab, Or.inl hpk.symm⟩
    · exact h ⟨ab, hab, Or.inr hpk.symm⟩
    · exact h ⟨ab, hab, Or.inl hpk.symm⟩
    · exact h ⟨ab, hab, Or.inr hpk.symm⟩

private lemma crosscapFrom_append (cs₁ cs₂ : List ℕ) :
    crosscapFrom (cs₁ ++ cs₂) = crosscapFrom cs₁ ++ crosscapFrom cs₂ := by
  simp [crosscapFrom]

private lemma invertWord_crosscapFrom (cs : List ℕ) :
    invertWord (crosscapFrom cs) = cs.reverse.flatMap fun c ↦ [(c, false), (c, false)] := by
  induction cs with
  | nil => simp [crosscapFrom, invertWord_def]
  | cons c t ih =>
    rw [crosscapFrom, List.flatMap_cons, invertWord_append]
    change invertWord (crosscapFrom t) ++ invertWord [(c, true), (c, true)] = _
    rw [ih]; simp [invertWord_def]

private lemma wordEquiv_crosscapFrom_eq_crosscapWord {cs : List ℕ} (hnd : cs.Nodup) :
    WordEquiv (crosscapFrom cs) (crosscapWord cs.length) := by
  let σ : ℕ → ℕ := fun x ↦ cs.idxOf x
  have hσ : ∀ p ∈ crosscapFrom cs, ∀ q ∈ crosscapFrom cs, σ p.1 = σ q.1 → p.1 = q.1 :=
    fun p hp _ _ heq ↦ (List.idxOf_inj (mem_crosscapFrom.mp hp).1).mp heq
  have hmap : (crosscapFrom cs).map (fun p ↦ (σ p.1, p.2)) = crosscapWord cs.length := by
    rw [crosscapWord_def]
    simp only [crosscapFrom, List.map_flatMap, List.map_cons, List.map_nil]
    have hidx : cs.map (fun c ↦ [(σ c, true), (σ c, true)]) =
        (List.range cs.length).map (fun i ↦ [(i, true), (i, true)]) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      simp [σ, List.Nodup.idxOf_getElem hnd i (by simpa using h1)]
    change (cs.map (fun c ↦ [(σ c, true), (σ c, true)])).flatten =
      ((List.range cs.length).map (fun i ↦ [(i, true), (i, true)])).flatten
    rw [hidx]
  exact wordEquiv_cast (wordEquiv_mapLabel _ σ hσ) rfl hmap

private lemma wordEquiv_handleFrom_eq_orientableWord {hs : List (ℕ × ℕ)}
    (hnd : (hs.flatMap fun ab ↦ [ab.1, ab.2]).Nodup) :
    WordEquiv (handleFrom hs) (orientableWord hs.length) := by
  let L := hs.flatMap fun ab ↦ [ab.1, ab.2]
  have hLlen : L.length = 2 * hs.length := by
    simp [L, List.length_flatMap, List.map_const', mul_comm]
  have hL_even : ∀ (ks : List (ℕ × ℕ)) (i : ℕ) (hi : i < ks.length),
      (ks.flatMap fun ab ↦ [ab.1, ab.2])[2 * i]'(by
        simp [List.length_flatMap, List.map_const']; omega) = ks[i].1 := by
    intro ks; induction ks with
    | nil => intro _ hi; cases hi
    | cons hd tl ih =>
      intro i hi; cases i with
      | zero => simp
      | succ j =>
        simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using ih j (by simpa using hi)
  have hL_odd : ∀ (ks : List (ℕ × ℕ)) (i : ℕ) (hi : i < ks.length),
      (ks.flatMap fun ab ↦ [ab.1, ab.2])[2 * i + 1]'(by
        simp [List.length_flatMap, List.map_const']; omega) = ks[i].2 := by
    intro ks; induction ks with
    | nil => intro _ hi; cases hi
    | cons hd tl ih =>
      intro i hi; cases i with
      | zero => simp
      | succ j =>
        simpa [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using ih j (by simpa using hi)
  let σ : ℕ → ℕ := fun x ↦ L.idxOf x
  have hmemL : ∀ p ∈ handleFrom hs, p.1 ∈ L := by
    intro p hp
    simp only [handleFrom, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨ab, hab, rfl | rfl | rfl | rfl⟩ <;>
      exact List.mem_flatMap.mpr ⟨ab, hab, by simp⟩
  have hσ : ∀ p ∈ handleFrom hs, ∀ q ∈ handleFrom hs, σ p.1 = σ q.1 → p.1 = q.1 :=
    fun p hp _ _ heq ↦ (List.idxOf_inj (hmemL p hp)).mp heq
  have hmap : (handleFrom hs).map (fun p ↦ (σ p.1, p.2)) = orientableWord hs.length := by
    rw [orientableWord_def]
    simp only [handleFrom, List.map_flatMap, List.map_cons, List.map_nil]
    have hidx : hs.map (fun ab ↦
          [(σ ab.1, true), (σ ab.2, true), (σ ab.1, false), (σ ab.2, false)]) =
        (List.range hs.length).map (fun i ↦
          [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < hs.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      have h1' : σ hs[i].1 = 2 * i := by
        dsimp only [σ]; rw [← hL_even hs i hi]
        exact List.Nodup.idxOf_getElem hnd (2 * i) (by change 2 * i < L.length; omega)
      have h2' : σ hs[i].2 = 2 * i + 1 := by
        dsimp only [σ]; rw [← hL_odd hs i hi]
        exact List.Nodup.idxOf_getElem hnd (2 * i + 1) (by change 2 * i + 1 < L.length; omega)
      simp [h1', h2']
    change (hs.map (fun ab ↦
        [(σ ab.1, true), (σ ab.2, true), (σ ab.1, false), (σ ab.2, false)])).flatten =
      ((List.range hs.length).map (fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)])).flatten
    rw [hidx]
  exact wordEquiv_cast (wordEquiv_mapLabel _ σ hσ) rfl hmap

private lemma wordEquiv_relabelHandle {W : List (ℕ × Bool)} {e d' d : ℕ}
    (hed' : d' ≠ e) (hed : d ≠ e) (hd' : FreshIn d' W) (hd : FreshIn d W) :
    WordEquiv ([(e, true), (d', false), (e, false), (d', true)] ++ W)
      ([(e, true), (d, true), (e, false), (d, false)] ++ W) := by
  have hflip := wordEquiv_flipLabel ([(e, true), (d', false), (e, false), (d', true)] ++ W) d'
  let σ : ℕ → ℕ := fun z ↦ if z = d' then d else z
  have hσ : ∀ p ∈ [(e, true), (d', true), (e, false), (d', false)] ++ W,
      ∀ q ∈ [(e, true), (d', true), (e, false), (d', false)] ++ W,
      σ p.1 = σ q.1 → p.1 = q.1 := by
    intro p hp q hq heq; dsimp only [σ] at heq
    by_cases hp' : p.1 = d' <;> by_cases hq' : q.1 = d'
    · exact hp'.trans hq'.symm
    · simp only [hp', hq', ↓reduceIte] at heq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | hW
      · exact (hed heq).elim
      · exact (hq' rfl).elim
      · exact (hed heq).elim
      · exact (hq' rfl).elim
      · exact (hd q hW heq.symm).elim
    · simp only [hp', hq', ↓reduceIte] at heq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | hW
      · exact (hed heq.symm).elim
      · exact (hp' rfl).elim
      · exact (hed heq.symm).elim
      · exact (hp' rfl).elim
      · exact (hd p hW heq).elim
    · simpa [hp', hq'] using heq
  have hrel := wordEquiv_mapLabel ([(e, true), (d', true), (e, false), (d', false)] ++ W) σ hσ
  exact wordEquiv_cast
    (wordEquiv_step hflip hrel (by simp [hed'.symm, map_flip_eq_of_freshIn hd']))
    rfl (by simp [σ, hed'.symm, map_ite_eq_of_freshIn hd'])

private lemma flipLabels_crosscapFrom_neg {cs : List ℕ} (hnd : cs.Nodup) (R : List (ℕ × Bool))
    (hdisj : ∀ p ∈ R, p.1 ∉ cs) :
    WordEquiv ((cs.flatMap fun c ↦ [(c, false), (c, false)]) ++ R) (crosscapFrom cs ++ R) := by
  induction cs generalizing R with
  | nil => exact wordEquiv_refl R
  | cons c t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hct, ht⟩
    have ht_fresh : FreshIn c (t.flatMap fun d ↦ [(d, false), (d, false)]) := by
      intro p hp hpc
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
      rcases hp with ⟨d, hd, rfl⟩; exact hct (hpc ▸ hd)
    have hR_fresh : FreshIn c R := fun p hp hpc ↦ hdisj p hp (by simp [hpc])
    have h1a := wordEquiv_flipLabel
      ([(c, false), (c, false)] ++ (t.flatMap fun d ↦ [(d, false), (d, false)]) ++ R) c
    have h1b := wordEquiv_rotate [(c, true), (c, true)]
      ((t.flatMap fun d ↦ [(d, false), (d, false)]) ++ R)
    have hdisj' : ∀ p ∈ R ++ [(c, true), (c, true)], p.1 ∉ t := by
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
      rcases hp with hR | rfl
      · exact fun hpt ↦ hdisj p hR (by simp [hpt])
      · exact hct
    have h2 := ih ht (R ++ [(c, true), (c, true)]) hdisj'
    have h3 := wordEquiv_rotate (crosscapFrom t ++ R) [(c, true), (c, true)]
    exact wordEquiv_cast
      (wordEquiv_step
        (wordEquiv_step
          (wordEquiv_step h1a h1b
            (by simp [List.map_append, map_flip_eq_of_freshIn ht_fresh,
              map_flip_eq_of_freshIn hR_fresh]))
          h2 (by simp [List.append_assoc]))
        h3 (by simp [List.append_assoc]))
      (by simp [List.flatMap_cons])
      (by simp [crosscapFrom, List.flatMap_cons])

private lemma wordEquiv_slideCrosscap {X Y : List (ℕ × Bool)} {d f : ℕ}
    (hd : FreshIn d (X ++ Y)) (hf : FreshIn f (X ++ Y)) :
    WordEquiv (X ++ [(d, true), (d, true)] ++ Y) ([(f, true), (f, true)] ++ X ++ Y) := by
  let e := max (freshLabel (X ++ Y)) (max d f + 1)
  have he : FreshIn e (X ++ Y) := freshIn_of_ge_freshLabel (le_max_left _ _)
  rcases (freshIn_append _ _ _).mp hd with ⟨hdX, hdY⟩
  rcases (freshIn_append _ _ _).mp hf with ⟨hfX, hfY⟩
  rcases (freshIn_append _ _ _).mp he with ⟨heX, heY⟩
  have h1 := wordEquiv_cutPaste_general_twisted (P₁ := X) (P₂ := []) (Q₁ := []) (Q₂ := Y)
    (a := d) (c := e) (s := true) (by omega)
    (by simp [freshIn_append, hdX, hdY])
    (by simp [freshIn_append, heX, heY])
  have h2 := wordEquiv_rotate (invertWord X ++ [(e, true)] ++ Y) [(e, true)]
  have h3 := wordEquiv_cutPaste_twisted (A := invertWord X) (B := Y)
    (a := e) (c := f) (s := true) (by omega)
    (by simp [freshIn_append, freshIn_invertWord, heX, heY])
    (by simp [freshIn_append, freshIn_invertWord, hfX, hfY])
  exact wordEquiv_cast
    (wordEquiv_step (wordEquiv_step h1 h2 (by simp [List.append_assoc])) h3
      (by simp [List.append_assoc]))
    (by simp [List.append_assoc])
    (by simp [invertWord_invertWord])

private lemma wordEquiv_extractHandle {A B C D : List (ℕ × Bool)} {a b d e : ℕ} {s t : Bool}
    (hab : a ≠ b) (hde : d ≠ e)
    (ha : FreshIn a (A ++ B ++ C ++ D)) (hb : FreshIn b (A ++ B ++ C ++ D))
    (hd : FreshIn d (A ++ B ++ C ++ D)) (he : FreshIn e (A ++ B ++ C ++ D)) :
    WordEquiv ([(a, s)] ++ A ++ [(b, t)] ++ B ++ [(a, !s)] ++ C ++ [(b, !t)] ++ D)
      ([(e, true), (d, true), (e, false), (d, false)] ++ C ++ B ++ A ++ D) := by
  let c := max (freshLabel (A ++ B ++ C ++ D)) (max (max a b) (max d e) + 1)
  let d' := c + 1
  have hc : FreshIn c (A ++ B ++ C ++ D) := freshIn_of_ge_freshLabel (le_max_left _ _)
  have hd' : FreshIn d' (A ++ B ++ C ++ D) := freshIn_of_ge_freshLabel (by omega)
  simp only [freshIn_append] at ha hb hd he hc hd'
  rcases ha with ⟨⟨⟨haA, haB⟩, haC⟩, haD⟩
  rcases hb with ⟨⟨⟨hbA, hbB⟩, hbC⟩, hbD⟩
  rcases hd with ⟨⟨⟨hdA, hdB⟩, hdC⟩, hdD⟩
  rcases he with ⟨⟨⟨heA, heB⟩, heC⟩, heD⟩
  rcases hc with ⟨⟨⟨hcA, hcB⟩, hcC⟩, hcD⟩
  rcases hd' with ⟨⟨⟨hd'A, hd'B⟩, hd'C⟩, hd'D⟩
  have hm1 := wordEquiv_cutPaste_general_untwisted
    (P₁ := []) (P₂ := A ++ [(b, t)]) (Q₁ := B) (Q₂ := C ++ [(b, !t)] ++ D)
    (a := a) (c := c) (s := s) (by omega)
    (by simp [freshIn_append, freshIn_cons, haA, haB, haC, haD, hab.symm])
    (by simp [freshIn_append, freshIn_cons, hcA, hcB, hcC, hcD, show b ≠ c by omega])
  have hm2a := wordEquiv_rotate (A ++ [(b, t), (c, false)] ++ C ++ [(b, !t)] ++ D)
    ([(c, true)] ++ B)
  have hm2b := wordEquiv_cutPaste_general_untwisted
    (P₁ := [(c, true)] ++ B ++ A) (P₂ := [(c, false)]) (Q₁ := C) (Q₂ := D)
    (a := b) (c := d') (s := t) (by omega)
    (by simp [freshIn_append, freshIn_cons, hbA, hbB, hbC, hbD, show c ≠ b by omega])
    (by simp [freshIn_append, freshIn_cons, hd'A, hd'B, hd'C, hd'D, show c ≠ d' by omega])
  have hm3a := wordEquiv_rotate ([(c, false), (d', false), (c, true)] ++ B ++ A ++ D)
    ([(d', true)] ++ C)
  have hm3b := wordEquiv_cutPaste_general_untwisted
    (P₁ := [(d', true)] ++ C) (P₂ := [(d', false)]) (Q₁ := []) (Q₂ := B ++ A ++ D)
    (a := c) (c := e) (s := false) (by omega)
    (by simp [freshIn_append, freshIn_cons, hcA, hcB, hcC, hcD, show d' ≠ c by omega])
    (by simp [freshIn_append, freshIn_cons, heA, heB, heC, heD, show d' ≠ e by omega])
  have hm4 := wordEquiv_rotate ([(d', false), (e, false), (d', true)] ++ C ++ B ++ A ++ D)
    [(e, true)]
  have hm5 := wordEquiv_relabelHandle (W := C ++ B ++ A ++ D) (e := e) (d' := d') (d := d)
    (by omega) hde
    (by simp [freshIn_append, hd'A, hd'B, hd'C, hd'D])
    (by simp [freshIn_append, hdA, hdB, hdC, hdD])
  exact wordEquiv_cast
    (wordEquiv_step (wordEquiv_step (wordEquiv_step (wordEquiv_step (wordEquiv_step
      (wordEquiv_step hm1 hm2a (by simp [List.append_assoc]))
      hm2b (by simp [List.append_assoc]))
      hm3a (by simp [List.append_assoc]))
      hm3b (by simp [List.append_assoc]))
      hm4 (by simp [List.append_assoc]))
      hm5 (by simp [List.append_assoc]))
    (by simp [List.append_assoc]) (by simp [List.append_assoc])

private lemma wordEquiv_slideHandle {X Y : List (ℕ × Bool)} {x y e d : ℕ}
    (hxy : x ≠ y) (hed : e ≠ d)
    (hx : FreshIn x (X ++ Y)) (hy : FreshIn y (X ++ Y))
    (he : FreshIn e (X ++ Y)) (hd : FreshIn d (X ++ Y)) :
    WordEquiv (X ++ [(x, true), (y, true), (x, false), (y, false)] ++ Y)
      ([(e, true), (d, true), (e, false), (d, false)] ++ X ++ Y) := by
  let c := max (freshLabel (X ++ Y)) (max (max x y) (max e d) + 1)
  let d' := c + 1
  have hc : FreshIn c (X ++ Y) := freshIn_of_ge_freshLabel (le_max_left _ _)
  have hd' : FreshIn d' (X ++ Y) := freshIn_of_ge_freshLabel (by omega)
  rcases (freshIn_append _ _ _).mp hx with ⟨hxX, hxY⟩
  rcases (freshIn_append _ _ _).mp hy with ⟨hyX, hyY⟩
  rcases (freshIn_append _ _ _).mp he with ⟨heX, heY⟩
  rcases (freshIn_append _ _ _).mp hd with ⟨hdX, hdY⟩
  rcases (freshIn_append _ _ _).mp hc with ⟨hcX, hcY⟩
  rcases (freshIn_append _ _ _).mp hd' with ⟨hd'X, hd'Y⟩
  have hm1 := wordEquiv_cutPaste_general_untwisted
    (P₁ := X) (P₂ := [(y, true)]) (Q₁ := []) (Q₂ := [(y, false)] ++ Y)
    (a := x) (c := c) (s := true) (by omega)
    (by simp [freshIn_append, freshIn_cons, hxX, hxY, hxy.symm])
    (by simp [freshIn_append, freshIn_cons, hcX, hcY, show y ≠ c by omega])
  have hm2a := wordEquiv_rotate ([(y, true), (c, false)] ++ X ++ [(y, false)] ++ Y) [(c, true)]
  have hm2b := wordEquiv_cutPaste_general_untwisted
    (P₁ := [(c, true)]) (P₂ := [(c, false)]) (Q₁ := X) (Q₂ := Y)
    (a := y) (c := d') (s := true) (by omega)
    (by simp [freshIn_append, freshIn_cons, hyX, hyY, show c ≠ y by omega])
    (by simp [freshIn_append, freshIn_cons, hd'X, hd'Y, show c ≠ d' by omega])
  have hm3a := wordEquiv_rotate ([(c, false), (d', false), (c, true)] ++ Y) ([(d', true)] ++ X)
  have hm3b := wordEquiv_cutPaste_general_untwisted
    (P₁ := [(d', true)] ++ X) (P₂ := [(d', false)]) (Q₁ := []) (Q₂ := Y)
    (a := c) (c := e) (s := false) (by omega)
    (by simp [freshIn_append, freshIn_cons, hcX, hcY, show d' ≠ c by omega])
    (by simp [freshIn_append, freshIn_cons, heX, heY, show d' ≠ e by omega])
  have hm4 := wordEquiv_rotate ([(d', false), (e, false), (d', true)] ++ X ++ Y) [(e, true)]
  have hm5 := wordEquiv_relabelHandle (W := X ++ Y) (e := e) (d' := d') (d := d)
    (by omega) hed.symm
    (by simp [freshIn_append, hd'X, hd'Y])
    (by simp [freshIn_append, hdX, hdY])
  exact wordEquiv_cast
    (wordEquiv_step (wordEquiv_step (wordEquiv_step (wordEquiv_step (wordEquiv_step
      (wordEquiv_step hm1 hm2a (by simp [List.append_assoc]))
      hm2b (by simp [List.append_assoc]))
      hm3a (by simp [List.append_assoc]))
      hm3b (by simp [List.append_assoc]))
      hm4 (by simp [List.append_assoc]))
      hm5 (by simp))
    (by simp [List.append_assoc]) (by simp)

/-! ### 3. Two-Phase Cut-and-Paste Normalization Loops -/

/-- Absorb one twisted pair from `R` into the crosscap prefix `crosscapFrom cs`, decreasing
`R.length` by `2`. -/
private lemma absorb_twisted_pair {cs : List ℕ} {R : List (ℕ × Bool)}
    (hnd : cs.Nodup) (hR : IsPairingList R) (hdisj : ∀ p ∈ R, p.1 ∉ cs)
    (hsplit : ∃ R₁ R₂ R₃ a s, R = R₁ ++ [(a, s)] ++ R₂ ++ [(a, s)] ++ R₃ ∧
      FreshIn a (R₁ ++ R₂ ++ R₃)) :
    ∃ (cs' : List ℕ) (R' : List (ℕ × Bool)),
      cs'.length = cs.length + 1 ∧ cs'.Nodup ∧ IsPairingList R' ∧
      (∀ p ∈ R', p.1 ∉ cs') ∧ R'.length + 2 = R.length ∧
      WordEquiv (crosscapFrom cs ++ R) (crosscapFrom cs' ++ R') := by
  rcases hsplit with ⟨R₁, R₂, R₃, a, s, rfl, ha⟩
  let C := crosscapFrom cs
  let W := C ++ R₁ ++ [(a, s)] ++ R₂ ++ [(a, s)] ++ R₃
  let d := freshLabel W
  let f := d + 1
  have hd_w : FreshIn d W := freshIn_of_ge_freshLabel le_rfl
  have hf_w : FreshIn f W := freshIn_of_ge_freshLabel (by omega)
  simp only [W, freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at hd_w hf_w ha
  rcases hd_w with ⟨⟨⟨⟨⟨hdC, hd1⟩, hda⟩, hd2⟩, _⟩, hd3⟩
  rcases hf_w with ⟨⟨⟨⟨⟨hfC, hf1⟩, _⟩, hf2⟩, _⟩, hf3⟩
  rcases ha with ⟨⟨ha1, ha2⟩, ha3⟩
  have haC : FreshIn a C := freshIn_crosscapFrom.mpr (hdisj (a, s) (by simp))
  have hr1 := wordEquiv_rotate (C ++ R₁) ([(a, s)] ++ R₂ ++ [(a, s)] ++ R₃)
  have hr2 := wordEquiv_cutPaste_twisted (A := R₂) (B := R₃ ++ C ++ R₁)
    (a := a) (c := d) (s := s) hda.symm
    (by simp [freshIn_append, ha1, ha2, ha3, haC])
    (by simp [freshIn_append, hd1, hd2, hd3, hdC])
  have hr3 := wordEquiv_rotate ([(d, true), (d, true)] ++ invertWord R₂ ++ R₃ ++ C) R₁
  have hr4 := wordEquiv_slideCrosscap
    (X := R₁) (Y := invertWord R₂ ++ R₃ ++ C) (d := d) (f := f)
    (by simp [freshIn_append, freshIn_invertWord, hd1, hd2, hd3, hdC])
    (by simp [freshIn_append, freshIn_invertWord, hf1, hf2, hf3, hfC])
  have hr5 := wordEquiv_rotate ([(f, true), (f, true)] ++ R₁ ++ invertWord R₂ ++ R₃) C
  have hR' : IsPairingList (R₁ ++ invertWord R₂ ++ R₃) := by
    intro b; by_cases hba : b = a
    · subst hba
      have h0 : (R₁ ++ R₂ ++ R₃).count (b, true) + (R₁ ++ R₂ ++ R₃).count (b, false) = 0 :=
        count_zero_of_freshIn (by simp [freshIn_append, ha1, ha2, ha3])
      simp only [count_label_append, labelCount_invertWord] at h0 ⊢; exact Or.inl h0
    · have hb := hR b
      simp only [count_label_append, count_singleton_ne (Ne.symm hba),
        labelCount_invertWord] at hb ⊢
      omega
  have hf_not_cs : f ∉ cs := freshIn_crosscapFrom.mp hfC
  have hdisj' : ∀ p ∈ R₁ ++ invertWord R₂ ++ R₃, p.1 ∉ cs ++ [f] := by
    intro p hp; simp only [List.mem_append, List.mem_singleton]; rintro (hpcs | hpf)
    · have hfr : FreshIn p.1 (R₁ ++ invertWord R₂ ++ R₃) := by
        simp only [freshIn_append, freshIn_invertWord]
        exact ⟨⟨fun q hq hEq ↦ hdisj q (by simp [hq]) (hEq ▸ hpcs),
          fun q hq hEq ↦ hdisj q (by simp [hq]) (hEq ▸ hpcs)⟩,
          fun q hq hEq ↦ hdisj q (by simp [hq]) (hEq ▸ hpcs)⟩
      exact hfr p hp rfl
    · have hfr : FreshIn f (R₁ ++ invertWord R₂ ++ R₃) := by
        simp [freshIn_append, freshIn_invertWord, hf1, hf2, hf3]
      exact hfr p hp hpf
  refine ⟨cs ++ [f], R₁ ++ invertWord R₂ ++ R₃, by simp,
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton f, fun x hx y hy hxy ↦
      hf_not_cs (by simpa [List.mem_singleton.mp hy, hxy] using hx)⟩,
    hR', hdisj', by simp [List.length_append]; omega, ?_⟩
  exact wordEquiv_cast
    (wordEquiv_step (wordEquiv_step (wordEquiv_step
      (wordEquiv_step hr1 hr2 (by simp [List.append_assoc]))
      hr3 (by simp [List.append_assoc]))
      hr4 (by simp [List.append_assoc]))
      hr5 (by simp [List.append_assoc]))
    (by simp [C, List.append_assoc])
    (by simp [crosscapFrom, C, List.append_assoc])

/-- Non-orientable normalization: any surface word `crosscapFrom cs ++ R` with `cs ≠ []` reduces
to `crosscapWord k` for some `k ≥ 1`. -/
private lemma reduceToCrosscaps :
    ∀ n : ℕ, ∀ (cs : List ℕ) (R : List (ℕ × Bool)),
      R.length ≤ n → cs ≠ [] → cs.Nodup → IsPairingList R →
      (∀ p ∈ R, p.1 ∉ cs) →
      ∃ k ≥ 1, WordEquiv (crosscapFrom cs ++ R) (crosscapWord k) := by
  intro n; induction n with
  | zero =>
    intro cs R hlen hcs hnd _ _
    have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hRnil
    exact ⟨cs.length, List.length_pos_of_ne_nil hcs,
      wordEquiv_cast (wordEquiv_crosscapFrom_eq_crosscapWord hnd) (by simp) rfl⟩
  | succ n ih =>
    intro cs R hlen hcs hnd hR hdisj
    by_cases hRnil : R = []
    · subst hRnil
      exact ⟨cs.length, List.length_pos_of_ne_nil hcs,
        wordEquiv_cast (wordEquiv_crosscapFrom_eq_crosscapWord hnd) (by simp) rfl⟩
    by_cases huntw : IsUntwisted R
    · by_cases hadj : ∃ P Q a s, R = P ++ [(a, s), (a, !s)] ++ Q
      · rcases hadj with ⟨P, Q, a, s, rfl⟩
        have ha_PQ : FreshIn a (P ++ Q) := by
          rw [FreshIn, ← labelCount_eq_zero_iff]
          have h2 := count_label_eq_two_of_mem hR (p := (a, s)) (by simp)
          have hpair : ([(a, s), (a, !s)] : List (ℕ × Bool)).count (a, true) +
              ([(a, s), (a, !s)] : List (ℕ × Bool)).count (a, false) = 2 := by cases s <;> simp
          simp only [count_label_append, hpair] at h2 ⊢; omega
        rcases (freshIn_append _ _ _).mp ha_PQ with ⟨haP, haQ⟩
        have ha_C : FreshIn a (crosscapFrom cs) := freshIn_crosscapFrom.mpr (hdisj (a, s) (by simp))
        have hCne : crosscapFrom cs ≠ [] := by
          cases h : cs with | nil => exact (hcs h).elim | cons _ _ => simp [crosscapFrom]
        have he1 := wordEquiv_rotate (crosscapFrom cs ++ P) ([(a, s), (a, !s)] ++ Q)
        have he2 := wordEquiv_cancel (A := Q ++ crosscapFrom cs ++ P) (a := a) (s := s)
          (by intro hnil; simp [hCne] at hnil) (by simp [freshIn_append, haP, haQ, ha_C])
        have he3 := wordEquiv_rotate Q (crosscapFrom cs ++ P)
        have hPQ : IsPairingList (P ++ Q) := by
          intro b; by_cases hba : b = a
          · subst hba; exact Or.inl (labelCount_eq_zero_iff.mpr ha_PQ)
          · have hb := hR b
            have h0 : ([(a, s), (a, !s)] : List (ℕ × Bool)).count (b, true) +
                ([(a, s), (a, !s)] : List (ℕ × Bool)).count (b, false) = 0 := by
              cases s <;> simp [Ne.symm hba]
            simp only [count_label_append, h0] at hb ⊢; omega
        obtain ⟨k, hk, hEq⟩ := ih cs (P ++ Q) (by simp [List.length_append] at hlen ⊢; omega)
          hcs hnd hPQ (fun p hp ↦ hdisj p (by rcases List.mem_append.mp hp with h | h <;> simp [h]))
        refine ⟨k, hk, wordEquiv_cast (wordEquiv_step (wordEquiv_step
          (wordEquiv_step he1 he2 (by simp [List.append_assoc]))
          he3 (by simp [List.append_assoc]))
          hEq (by simp [List.append_assoc])) (by simp [List.append_assoc]) rfl⟩
      · obtain ⟨R₀, R₁, R₂, R₃, R₄, a, b, s, t, hab, rfl, hfa, hfb⟩ :=
          pigeonhole_linked_pair hR huntw hRnil (fun P Q a s h ↦ hadj ⟨P, Q, a, s, h⟩)
        obtain ⟨cs', c, rfl⟩ : ∃ cs' c, cs = cs' ++ [c] := by
          cases h : cs.reverse with
          | nil => exact (hcs (List.reverse_eq_nil_iff.mp h)).elim
          | cons c t => exact ⟨t.reverse, c, by simpa using congrArg List.reverse h⟩
        have hnd' : cs'.Nodup := (List.nodup_append.mp hnd).1
        have hc_not_cs' : c ∉ cs' := fun hc ↦ (List.nodup_append.mp hnd).2.2 c hc c (by simp) rfl
        let C' := crosscapFrom cs'
        let W := (C' ++ [(c, true), (c, true)]) ++
          (R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄)
        let e := freshLabel W
        let f := e + 1
        have he_w : FreshIn e W := freshIn_of_ge_freshLabel le_rfl
        have hf_w : FreshIn f W := freshIn_of_ge_freshLabel (by omega)
        simp only [W, freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at he_w hf_w hfa hfb
        rcases he_w with ⟨⟨heC', hec, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨he0, hea⟩, he1⟩, heb⟩, he2⟩, _⟩, he3⟩, _⟩, he4⟩⟩
        rcases hf_w with ⟨⟨hfC', hfc, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hf0, _⟩, hf1⟩, hfb'⟩, hf2⟩, _⟩, hf3⟩, _⟩, hf4⟩⟩
        rcases hfa with ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩
        rcases hfb with ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩
        have haC' : FreshIn a C' := freshIn_crosscapFrom.mpr (fun h ↦
          hdisj (a, s) (by simp) (by simp [h]))
        have ha_c : c ≠ a := fun hca ↦ hdisj (a, s) (by simp) (by simp [hca])
        have hcC' : FreshIn c C' := freshIn_crosscapFrom.mpr hc_not_cs'
        have hcR : FreshIn c (R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++
            [(b, !t)] ++ R₄) := fun p hp hpc ↦ hdisj p hp (by simp [hpc])
        simp only [freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at hcR
        rcases hcR with ⟨⟨⟨⟨⟨⟨⟨⟨hc0, _⟩, hc1⟩, hcb⟩, hc2⟩, _⟩, hc3⟩, _⟩, hc4⟩
        have hm0 := wordEquiv_rotate (C' ++ [(c, true)]) ([(c, true)] ++ R₀ ++ [(a, s)] ++ R₁ ++
          [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄)
        have hm1 := wordEquiv_cutPaste_general_untwisted
          (P₁ := [(c, true)] ++ R₀) (P₂ := R₁ ++ [(b, t)] ++ R₂)
          (Q₁ := []) (Q₂ := R₃ ++ [(b, !t)] ++ R₄ ++ C' ++ [(c, true)])
          (a := a) (c := e) (s := s) hea.symm
          (by simp [freshIn_append, freshIn_cons, freshIn_nil_iff, ha0, ha1, ha2, ha3, ha4,
            haC', ha_c, hab.symm])
          (by simp [freshIn_append, freshIn_cons, freshIn_nil_iff, he0, he1, he2, he3, he4,
            heC', hec, heb])
        have hm2a := wordEquiv_rotate (R₁ ++ [(b, t)] ++ R₂ ++ [(e, false)])
          ([(c, true)] ++ R₀ ++ R₃ ++ [(b, !t)] ++ R₄ ++ C' ++ [(c, true), (e, true)])
        let Rmid := invertWord R₄ ++ [(b, t)] ++ invertWord R₃ ++ invertWord R₀ ++
          [(e, true)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(e, false)]
        have hm2b := wordEquiv_cutPaste_twisted
          (A := R₀ ++ R₃ ++ [(b, !t)] ++ R₄ ++ C')
          (B := [(e, true)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(e, false)])
          (a := c) (c := f) (s := true) hfc.symm
          (by simp [freshIn_append, freshIn_cons, freshIn_nil_iff, hc0, hc1, hc2, hc3, hc4,
            hcC', hcb, hec.symm])
          (by simp [freshIn_append, freshIn_cons, freshIn_nil_iff, hf0, hf1, hf2, hf3, hf4,
            hfC', hfb', show e ≠ f by omega])
        have hdisj_Rmid_cs' : ∀ p ∈ Rmid, p.1 ∉ cs' := by
          intro p hp hpcs'
          have hR_p : FreshIn p.1 (R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++
              R₃ ++ [(b, !t)] ++ R₄) := fun q hq hEq ↦ hdisj q hq (by simp [hEq ▸ hpcs'])
          simp only [freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at hR_p
          rcases hR_p with ⟨⟨⟨⟨⟨⟨⟨⟨hp0, _⟩, hp1⟩, hpb⟩, hp2⟩, _⟩, hp3⟩, _⟩, hp4⟩
          have he_p : e ≠ p.1 := (heC' (p.1, true) (mem_crosscapFrom.mpr ⟨hpcs', rfl⟩)).symm
          have hfr : FreshIn p.1 Rmid := by
            simp [Rmid, freshIn_append, freshIn_cons, freshIn_nil_iff, freshIn_invertWord,
              hp0, hp1, hp2, hp3, hp4, hpb, he_p]
          exact hfr p hp rfl
        have hf_not_cs' : f ∉ cs' := freshIn_crosscapFrom.mp hfC'
        have hm3 : WordEquiv ([(f, true), (f, true)] ++ invertWord C' ++ Rmid)
            (crosscapFrom (f :: cs'.reverse) ++ Rmid) := by
          have hrA := wordEquiv_rotate [(f, true), (f, true)] (invertWord C' ++ Rmid)
          have hdisj_mid : ∀ p ∈ Rmid ++ [(f, true), (f, true)], p.1 ∉ cs'.reverse := by
            intro p hp; rw [List.mem_reverse]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
            rcases hp with h | rfl
            · exact hdisj_Rmid_cs' p h
            · exact hf_not_cs'
          have hrB := flipLabels_crosscapFrom_neg (List.nodup_reverse.mpr hnd')
            (Rmid ++ [(f, true), (f, true)]) hdisj_mid
          have hrC := wordEquiv_rotate (crosscapFrom cs'.reverse ++ Rmid) [(f, true), (f, true)]
          exact wordEquiv_cast
            (wordEquiv_step
              (wordEquiv_step hrA hrB
                (by rw [← invertWord_crosscapFrom]; simp [C', List.append_assoc]))
              hrC (by simp [List.append_assoc]))
            (by simp)
            (by simp [crosscapFrom, List.flatMap_cons])
        have hRmid_pair : IsPairingList Rmid := by
          intro x; by_cases hxe : x = e
          · rw [hxe]
            dsimp only [Rmid]
            simp only [count_label_append, labelCount_invertWord, count_singleton_same,
              count_singleton_ne heb, count_zero_of_freshIn he4, count_zero_of_freshIn he3,
              count_zero_of_freshIn he0, count_zero_of_freshIn he1, count_zero_of_freshIn he2]
            exact Or.inr trivial
          · by_cases hxa : x = a
            · rw [hxa]
              have h0 : (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄).count (a, true) +
                  (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄).count (a, false) = 0 :=
                count_zero_of_freshIn (by simp [freshIn_append, ha0, ha1, ha2, ha3, ha4])
              dsimp only [Rmid]
              simp only [count_label_append, labelCount_invertWord,
                count_singleton_ne hab.symm, count_singleton_ne (Ne.symm (hxa ▸ hxe))] at h0 ⊢
              exact Or.inl (by omega)
            · have hxR := hR x
              dsimp only [Rmid]
              simp only [count_label_append, labelCount_invertWord, count_singleton_flip,
                count_singleton_ne (Ne.symm hxa), count_singleton_ne (Ne.symm hxe)] at hxR ⊢
              omega
        have hf_Rmid : FreshIn f Rmid := by
          simp [Rmid, freshIn_append, freshIn_cons, freshIn_nil_iff, freshIn_invertWord,
            hf0, hf1, hf2, hf3, hf4, hfb', show e ≠ f by omega]
        have hdisj_fcs' : ∀ p ∈ Rmid, p.1 ∉ f :: cs'.reverse := by
          intro p hp; simp only [List.mem_cons, List.mem_reverse]; rintro (hpf | hpcs)
          · exact hf_Rmid p hp hpf
          · exact hdisj_Rmid_cs' p hp hpcs
        have hRmid_tw : ∃ P₁ P₂ P₃ a₀ s₀, Rmid = P₁ ++ [(a₀, s₀)] ++ P₂ ++ [(a₀, s₀)] ++ P₃ ∧
            FreshIn a₀ (P₁ ++ P₂ ++ P₃) :=
          ⟨invertWord R₄, invertWord R₃ ++ invertWord R₀ ++ [(e, true)] ++ R₁,
            R₂ ++ [(e, false)], b, t, by simp [Rmid, List.append_assoc], by
            simp [freshIn_append, freshIn_cons, freshIn_nil_iff, freshIn_invertWord,
              hb0, hb1, hb2, hb3, hb4, heb.symm]⟩
        obtain ⟨cs_next, R_next, hlen_cs, hnd_next, hR_next, hdisj_next, hRlen_next, hEq_next⟩ :=
          absorb_twisted_pair
            (List.nodup_cons.mpr ⟨by simpa [List.mem_reverse] using hf_not_cs',
              List.nodup_reverse.mpr hnd'⟩)
            hRmid_pair hdisj_fcs' hRmid_tw
        have hRmid_len : Rmid.length = (R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++
            [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄).length := by
          simp only [Rmid, List.length_append, List.length_cons, List.length_nil,
            invertWord_length]; omega
        obtain ⟨k, hk, hfin⟩ := ih cs_next R_next (by omega)
          (List.ne_nil_of_length_pos (by omega)) hnd_next hR_next hdisj_next
        refine ⟨k, hk, wordEquiv_cast
          (wordEquiv_step (wordEquiv_step (wordEquiv_step (wordEquiv_step
            (wordEquiv_step hm0 hm1 (by simp [List.append_assoc]))
            hm2a (by simp [List.append_assoc]))
            hm2b (by simp [List.append_assoc]))
            hm3 (by simp [Rmid, invertWord_def, List.append_assoc]))
            (wordEquiv_trans hEq_next hfin) rfl)
          (by simp [crosscapFrom, C', List.append_assoc]) rfl⟩
    · obtain ⟨cs', R', hlen_cs, hnd', hR', hdisj', hRlen', hEq'⟩ :=
        absorb_twisted_pair hnd hR hdisj (exists_twisted_split hR huntw)
      obtain ⟨k, hk, hfin⟩ := ih cs' R' (by omega)
        (List.ne_nil_of_length_pos (by omega)) hnd' hR' hdisj'
      exact ⟨k, hk, wordEquiv_trans hEq' hfin⟩

/-- Orientable normalization: any untwisted surface word `handleFrom hs ++ R` reduces to
`sphereWord` or `orientableWord g` (`g ≥ 1`). -/
private lemma reduceOrientable :
    ∀ n : ℕ, ∀ (hs : List (ℕ × ℕ)) (R : List (ℕ × Bool)),
      R.length ≤ n →
      (hs.flatMap fun ab ↦ [ab.1, ab.2]).Nodup →
      IsPairingList R → IsUntwisted R →
      (∀ p ∈ R, p.1 ∉ hs.flatMap fun ab ↦ [ab.1, ab.2]) →
      (hs ≠ [] ∨ R ≠ []) →
      WordEquiv (handleFrom hs ++ R) sphereWord ∨
        ∃ g ≥ 1, WordEquiv (handleFrom hs ++ R) (orientableWord g) := by
  intro n; induction n with
  | zero =>
    intro hs R hlen hnd _ _ _ hne
    have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hRnil
    exact Or.inr ⟨hs.length, List.length_pos_of_ne_nil (hne.resolve_right (fun h ↦ h rfl)),
      wordEquiv_cast (wordEquiv_handleFrom_eq_orientableWord hnd) (by simp) rfl⟩
  | succ n ih =>
    intro hs R hlen hnd hR hu hdisj hne
    by_cases hRnil : R = []
    · subst hRnil
      exact Or.inr ⟨hs.length, List.length_pos_of_ne_nil (hne.resolve_right (fun h ↦ h rfl)),
        wordEquiv_cast (wordEquiv_handleFrom_eq_orientableWord hnd) (by simp) rfl⟩
    by_cases hadj : ∃ P Q a s, R = P ++ [(a, s), (a, !s)] ++ Q
    · rcases hadj with ⟨P, Q, a, s, rfl⟩
      have ha_PQ : FreshIn a (P ++ Q) := by
        rw [FreshIn, ← labelCount_eq_zero_iff]
        have h2 := count_label_eq_two_of_mem hR (p := (a, s)) (by simp)
        have hpair : ([(a, s), (a, !s)] : List (ℕ × Bool)).count (a, true) +
            ([(a, s), (a, !s)] : List (ℕ × Bool)).count (a, false) = 2 := by cases s <;> simp
        simp only [count_label_append, hpair] at h2 ⊢; omega
      rcases (freshIn_append _ _ _).mp ha_PQ with ⟨haP, haQ⟩
      by_cases hrem : hs = [] ∧ P ++ Q = []
      · rcases hrem with ⟨rfl, hPQ0⟩
        rcases List.append_eq_nil_iff.mp hPQ0 with ⟨rfl, rfl⟩
        left
        have h1 : WordEquiv (handleFrom [] ++ ([] ++ [(a, s), (a, !s)] ++ [])) [(0, s), (0, !s)] :=
          wordEquiv_cast
            (wordEquiv_mapLabel [(a, s), (a, !s)] (fun _ ↦ 0) (fun p hp q hq _ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
              rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl))
            (by simp [handleFrom]) (by simp)
        cases s
        · exact wordEquiv_trans h1 (wordEquiv_cast
            (wordEquiv_flipLabel [(0, false), (0, true)] 0) rfl (by simp [sphereWord_def]))
        · exact wordEquiv_cast h1 rfl (by simp [sphereWord_def])
      · have hne' : hs ≠ [] ∨ P ++ Q ≠ [] := by by_contra h; push Not at h; exact hrem h
        have hQHP : Q ++ handleFrom hs ++ P ≠ [] := by
          intro hnil
          rcases List.append_eq_nil_iff.mp hnil with ⟨hQH, rfl⟩
          rcases List.append_eq_nil_iff.mp hQH with ⟨rfl, hH⟩
          have hhs0 : hs = [] := by
            cases h : hs with | nil => rfl | cons _ _ => simp [handleFrom, h] at hH
          exact hrem ⟨hhs0, rfl⟩
        have ha_H : FreshIn a (handleFrom hs) := freshIn_handleFrom.mpr (hdisj (a, s) (by simp))
        have he1 := wordEquiv_rotate (handleFrom hs ++ P) ([(a, s), (a, !s)] ++ Q)
        have he2 := wordEquiv_cancel (a := a) (s := s) hQHP
          (by simp [freshIn_append, haP, haQ, ha_H])
        have he3 := wordEquiv_rotate Q (handleFrom hs ++ P)
        have hstep : WordEquiv (handleFrom hs ++ (P ++ [(a, s), (a, !s)] ++ Q))
            (handleFrom hs ++ (P ++ Q)) :=
          wordEquiv_cast
            (wordEquiv_step (wordEquiv_step he1 he2 (by simp [List.append_assoc])) he3
              (by simp [List.append_assoc]))
            (by simp [List.append_assoc]) (by simp [List.append_assoc])
        have hPQ : IsPairingList (P ++ Q) := by
          intro b; by_cases hba : b = a
          · subst hba; exact Or.inl (labelCount_eq_zero_iff.mpr ha_PQ)
          · have hb := hR b
            have h0 : ([(a, s), (a, !s)] : List (ℕ × Bool)).count (b, true) +
                ([(a, s), (a, !s)] : List (ℕ × Bool)).count (b, false) = 0 := by
              cases s <;> simp [Ne.symm hba]
            simp only [count_label_append, h0] at hb ⊢; omega
        have hPQu : IsUntwisted (P ++ Q) := by
          intro b; have hb := hu b
          have hbal : ([(a, s), (a, !s)] : List (ℕ × Bool)).count (b, true) =
              ([(a, s), (a, !s)] : List (ℕ × Bool)).count (b, false) := by
            by_cases hba : b = a
            · subst hba; cases s <;> simp
            · cases s <;> simp [Ne.symm hba]
          simp only [List.count_append] at hb ⊢; omega
        rcases ih hs (P ++ Q) (by simp [List.length_append] at hlen ⊢; omega) hnd hPQ hPQu
          (fun p hp ↦ hdisj p (by rcases List.mem_append.mp hp with h | h <;> simp [h])) hne' with
          hS | ⟨g, hg, hG⟩
        · exact Or.inl (wordEquiv_trans hstep hS)
        · exact Or.inr ⟨g, hg, wordEquiv_trans hstep hG⟩
    · obtain ⟨R₀, R₁, R₂, R₃, R₄, a, b, s, t, hab, rfl, hfa, hfb⟩ :=
        pigeonhole_linked_pair hR hu hRnil (fun P Q a s h ↦ hadj ⟨P, Q, a, s, h⟩)
      let H := handleFrom hs
      let W := H ++ (R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄)
      let d₁ := freshLabel W
      let e₁ := d₁ + 1
      let d₂ := d₁ + 2
      let e₂ := d₁ + 3
      have hfr : ∀ k, d₁ ≤ k →
          FreshIn k H ∧ FreshIn k R₀ ∧ FreshIn k R₁ ∧ FreshIn k R₂ ∧
            FreshIn k R₃ ∧ FreshIn k R₄ := fun k hk ↦ by
        have hw := freshIn_of_ge_freshLabel (w := W) hk
        simp only [W, freshIn_append, freshIn_cons, freshIn_nil_iff, and_true] at hw
        rcases hw with ⟨hkH, ⟨⟨⟨⟨⟨⟨⟨⟨hk0, _⟩, hk1⟩, _⟩, hk2⟩, _⟩, hk3⟩, _⟩, hk4⟩⟩
        exact ⟨hkH, hk0, hk1, hk2, hk3, hk4⟩
      obtain ⟨hd1H, hd10, hd11, hd12, hd13, hd14⟩ := hfr d₁ le_rfl
      obtain ⟨he1H, he10, he11, he12, he13, he14⟩ := hfr e₁ (by omega)
      obtain ⟨hd2H, hd20, hd21, hd22, hd23, hd24⟩ := hfr d₂ (by omega)
      obtain ⟨he2H, he20, he21, he22, he23, he24⟩ := hfr e₂ (by omega)
      simp only [freshIn_append] at hfa hfb
      rcases hfa with ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      rcases hfb with ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩
      have haH : FreshIn a H := freshIn_handleFrom.mpr (hdisj (a, s) (by simp))
      have hbH : FreshIn b H := freshIn_handleFrom.mpr (hdisj (b, t) (by simp))
      have hm1 := wordEquiv_rotate (H ++ R₀)
        ([(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄)
      have hm2 := wordEquiv_extractHandle (A := R₁) (B := R₂) (C := R₃) (D := R₄ ++ H ++ R₀)
        (a := a) (b := b) (d := d₁) (e := e₁) (s := s) (t := t) hab (by omega)
        (by simp [freshIn_append, ha0, ha1, ha2, ha3, ha4, haH])
        (by simp [freshIn_append, hb0, hb1, hb2, hb3, hb4, hbH])
        (by simp [freshIn_append, hd10, hd11, hd12, hd13, hd14, hd1H])
        (by simp [freshIn_append, he10, he11, he12, he13, he14, he1H])
      have hm3 := wordEquiv_rotate
        ([(e₁, true), (d₁, true), (e₁, false), (d₁, false)] ++ R₃ ++ R₂ ++ R₁ ++ R₄ ++ H) R₀
      have hm4 := wordEquiv_slideHandle
        (X := R₀) (Y := R₃ ++ R₂ ++ R₁ ++ R₄ ++ H) (x := e₁) (y := d₁) (e := e₂) (d := d₂)
        (by omega) (by omega)
        (by simp [freshIn_append, he10, he11, he12, he13, he14, he1H])
        (by simp [freshIn_append, hd10, hd11, hd12, hd13, hd14, hd1H])
        (by simp [freshIn_append, he20, he21, he22, he23, he24, he2H])
        (by simp [freshIn_append, hd20, hd21, hd22, hd23, hd24, hd2H])
      have hm5 := wordEquiv_rotate
        ([(e₂, true), (d₂, true), (e₂, false), (d₂, false)] ++ R₀ ++ R₃ ++ R₂ ++ R₁ ++ R₄) H
      let R' := R₀ ++ R₃ ++ R₂ ++ R₁ ++ R₄
      have hstep : WordEquiv
          (H ++ (R₀ ++ [(a, s)] ++ R₁ ++ [(b, t)] ++ R₂ ++ [(a, !s)] ++ R₃ ++ [(b, !t)] ++ R₄))
          (handleFrom (hs ++ [(e₂, d₂)]) ++ R') :=
        wordEquiv_cast
          (wordEquiv_step (wordEquiv_step (wordEquiv_step
            (wordEquiv_step hm1 hm2 (by simp [List.append_assoc]))
            hm3 (by simp [List.append_assoc]))
            hm4 (by simp [List.append_assoc]))
            hm5 (by simp [List.append_assoc]))
          (by simp [List.append_assoc]) (by simp [handleFrom, H, R', List.append_assoc])
      have hR' : IsPairingList R' := by
        intro x; by_cases hxa : x = a
        · rw [hxa]
          have h0 : (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄).count (a, true) +
              (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄).count (a, false) = 0 :=
            count_zero_of_freshIn (by simp [freshIn_append, ha0, ha1, ha2, ha3, ha4])
          dsimp only [R']; simp only [count_label_append] at h0 ⊢; exact Or.inl (by omega)
        · by_cases hxb : x = b
          · rw [hxb]
            have h0 : (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄).count (b, true) +
                (R₀ ++ R₁ ++ R₂ ++ R₃ ++ R₄).count (b, false) = 0 :=
              count_zero_of_freshIn (by simp [freshIn_append, hb0, hb1, hb2, hb3, hb4])
            dsimp only [R']; simp only [count_label_append] at h0 ⊢; exact Or.inl (by omega)
          · have hx := hR x
            dsimp only [R']
            simp only [count_label_append, count_singleton_ne (Ne.symm hxa),
              count_singleton_ne (Ne.symm hxb)] at hx ⊢; omega
      have hR'u : IsUntwisted R' := by
        intro x; have hx := hu x
        have hba : ([(a, s)] : List (ℕ × Bool)).count (x, true) +
            ([(a, !s)] : List (ℕ × Bool)).count (x, true) =
            ([(a, s)] : List (ℕ × Bool)).count (x, false) +
            ([(a, !s)] : List (ℕ × Bool)).count (x, false) := by
          by_cases hxa : x = a
          · subst hxa; cases s <;> simp
          · cases s <;> simp [Ne.symm hxa]
        have hbb : ([(b, t)] : List (ℕ × Bool)).count (x, true) +
            ([(b, !t)] : List (ℕ × Bool)).count (x, true) =
            ([(b, t)] : List (ℕ × Bool)).count (x, false) +
            ([(b, !t)] : List (ℕ × Bool)).count (x, false) := by
          by_cases hxb : x = b
          · subst hxb; cases t <;> simp
          · cases t <;> simp [Ne.symm hxb]
        dsimp only [R']; simp only [List.count_append] at hx ⊢; omega
      have he2_not_hs : e₂ ∉ hs.flatMap fun ab ↦ [ab.1, ab.2] := freshIn_handleFrom.mp he2H
      have hd2_not_hs : d₂ ∉ hs.flatMap fun ab ↦ [ab.1, ab.2] := freshIn_handleFrom.mp hd2H
      have hnd' : ((hs ++ [(e₂, d₂)]).flatMap fun ab ↦ [ab.1, ab.2]).Nodup := by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.nodup_append.mpr ⟨hnd, by simp [show e₂ ≠ d₂ by omega], ?_⟩
        intro x hx y hy hxy; subst hxy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact he2_not_hs hx
        · exact hd2_not_hs hx
      have hdisj' : ∀ p ∈ R', p.1 ∉ (hs ++ [(e₂, d₂)]).flatMap fun ab ↦ [ab.1, ab.2] := by
        intro p hp
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        have he2R' : FreshIn e₂ R' := by simp [R', freshIn_append, he20, he21, he22, he23, he24]
        have hd2R' : FreshIn d₂ R' := by simp [R', freshIn_append, hd20, hd21, hd22, hd23, hd24]
        rintro (h1 | h2 | h3)
        · exact hdisj p (by
            simp only [R', List.mem_append] at hp ⊢
            rcases hp with (((h | h) | h) | h) | h <;> simp [h]) h1
        · exact he2R' p hp h2
        · exact hd2R' p hp h3
      rcases ih (hs ++ [(e₂, d₂)]) R' (by simp [R', List.length_append] at hlen ⊢; omega)
        hnd' hR' hR'u hdisj' (Or.inl (by simp)) with hS | ⟨g, hg, hG⟩
      · exact Or.inl (wordEquiv_trans hstep hS)
      · exact Or.inr ⟨g, hg, wordEquiv_trans hstep hG⟩

/-! ### 4. Classification Theorems -/

/-- **Polygonal surface normal-form classification**: every closed polygonal surface quotient
`PolygonQuotient w` (`IsSurfaceWord w`) is homeomorphic to the sphere quotient
`PolygonQuotient sphereWord`, to an orientable genus-`g` quotient
`PolygonQuotient (orientableWord g)` (`g ≥ 1`), or to a non-orientable crosscap quotient
`PolygonQuotient (crosscapWord k)` (`k ≥ 1`). -/
theorem polygonQuotient_normalForm {w : List (ℕ × Bool)} (hw : IsSurfaceWord w) :
    Nonempty (PolygonQuotient w ≃ₜ PolygonQuotient sphereWord) ∨
    (∃ g ≥ 1, Nonempty (PolygonQuotient w ≃ₜ PolygonQuotient (orientableWord g))) ∨
    (∃ k ≥ 1, Nonempty (PolygonQuotient w ≃ₜ PolygonQuotient (crosscapWord k))) := by
  have hpair : IsPairingList w := ((isSurfaceWord_def w).mp hw).2
  have hne : w ≠ [] := ((isSurfaceWord_def w).mp hw).1
  by_cases hu : IsUntwisted w
  · rcases reduceOrientable w.length [] w le_rfl (by simp) hpair hu (by simp) (Or.inr hne) with
      hS | ⟨g, hg, hG⟩
    · exact Or.inl (wordEquiv_cast hS (by simp [handleFrom]) rfl)
    · exact Or.inr (Or.inl ⟨g, hg, wordEquiv_cast hG (by simp [handleFrom]) rfl⟩)
  · obtain ⟨cs, R, hlen_cs, hnd, hR, hdisj, _, hEq⟩ :=
      absorb_twisted_pair (cs := []) List.nodup_nil hpair (by simp)
        (exists_twisted_split hpair hu)
    obtain ⟨k, hk, hK⟩ := reduceToCrosscaps R.length cs R le_rfl
      (List.ne_nil_of_length_pos (by omega)) hnd hR hdisj
    exact Or.inr (Or.inr ⟨k, hk,
      wordEquiv_trans (wordEquiv_cast hEq (by simp [crosscapFrom]) rfl) hK⟩)

/-- Combining `polygonQuotient_normalForm` with the open Möbius strip obstruction, any oriented
Hausdorff topological 2-manifold homeomorphic to `PolygonQuotient w` (`IsSurfaceWord w`) is
homeomorphic to `PolygonQuotient sphereWord` or `PolygonQuotient (orientableWord g)` for some
`g ≥ 1`. -/
theorem polygonQuotient_orientable_of_homologicalOrientation
    {S E : Type} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    {w : List (ℕ × Bool)} (hw : IsSurfaceWord w)
    (e : S ≃ₜ PolygonQuotient w) :
    Nonempty (S ≃ₜ PolygonQuotient sphereWord) ∨
    (∃ g ≥ 1, Nonempty (S ≃ₜ PolygonQuotient (orientableWord g))) := by
  rcases polygonQuotient_normalForm hw with hS | ⟨g, hg, hG⟩ | ⟨k, hk, hK⟩
  · rcases hS with ⟨hS⟩; exact Or.inl ⟨e.trans hS⟩
  · rcases hG with ⟨hG⟩; exact Or.inr ⟨g, hg, ⟨e.trans hG⟩⟩
  · exfalso
    rcases hK with ⟨hK⟩
    exact not_nonempty_homologicalOrientation_of_homeomorph_crosscapWord hE hk (e.trans hK) hO

/-- If an oriented Hausdorff topological 2-manifold `S` has positive homological surface genus
`0 < TauCeti.surfaceGenus S` and is homeomorphic to `PolygonQuotient w` (`IsSurfaceWord w`), then
`S` is homeomorphic to `PolygonQuotient (orientableWord g)` for some `g ≥ 1`. -/
theorem polygonQuotient_orientable_of_homologicalOrientation_of_surfaceGenus_pos
    {S E : Type} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 0 < TauCeti.surfaceGenus S)
    {w : List (ℕ × Bool)} (hw : IsSurfaceWord w)
    (e : S ≃ₜ PolygonQuotient w) :
    ∃ g ≥ 1, Nonempty (S ≃ₜ PolygonQuotient (orientableWord g)) := by
  rcases polygonQuotient_orientable_of_homologicalOrientation hE hO hw e with hS | hG
  · exfalso
    rcases hS with ⟨hS⟩
    rcases polygonQuotient_sphereWord_homeomorph with ⟨hSph⟩
    have h0 : TauCeti.surfaceGenus S = 0 := by
      rw [(hS.trans hSph).surfaceGenus_eq, TauCeti.surfaceGenus_onePoint_complex]
    omega
  · exact hG

end Homeomorph.MappingClassGroup
