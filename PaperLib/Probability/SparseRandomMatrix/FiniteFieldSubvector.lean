module

public import PaperLib.Probability.SparseRandomMatrix.RademacherSignedSum

/-!
# Structured Subvector Counting over Finite Rings via Sequential Peeling

Combinatorial counting bounds for vectors $a \in (\mathbb{Z}/p\mathbb{Z})^n$ whose coordinate
restrictions exhibit abnormally large $\delta$-spread Rademacher zero-sum counts:

1. **Bad subvector set (`badSubvectorSet`)**: vectors $a \in (\mathbb{Z}/p\mathbb{Z})^n$ with
   support size at least $s_1$ such that every subset $I \subseteq \{1, \dots, n\}$ containing at
   least $s_2$ nonzero coordinates of $a$ has $\delta$-spread Rademacher zero-sum count at least
   $t \cdot 2^{2k} |I|^{2k} / p$, together with `mem_badSubvectorSet_iff`.
2. **Sequential coordinate peeling bound (`card_badSubvectorSet_le`)**: upper bound
   $|\mathrm{badSubvectorSet}(p, n, k, s_1, s_2, \delta, t)| \le
   (2 / \delta)^n (s_2 / s_1)^{2k - 1} p^n t^{-n + s_2}$
   for $p \ge 1$, $\delta > 0$, $1 \le k$, $1 \le s_2 \le s_1 \le n$, and $1 \le t \le p$.

## Main declarations

* `PaperLib.ProbabilityTheory.badSubvectorSet`,
  `PaperLib.ProbabilityTheory.mem_badSubvectorSet_iff`,
  `PaperLib.ProbabilityTheory.card_badSubvectorSet_le`.
-/

public section
noncomputable section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Structured subvector counting via sequential peeling -/

section BadSubvectorCounting

/-- Set of vectors `a : Fin n → ZMod p` with support size at least `s₁` such that every
coordinate subset `I : Finset (Fin n)` with at least `s₂` nonzero coordinates of `a` has
`δ`-spread Rademacher zero-sum count at least `t * 2 ^ (2 * k) * I.card ^ (2 * k) / p`. -/
def badSubvectorSet (p n k s₁ s₂ : ℕ) [NeZero p] (δ t : ℝ) : Finset (Fin n → ZMod p) :=
  Finset.univ.filter fun a : Fin n → ZMod p ↦
    s₁ ≤ (Finset.univ.filter fun j ↦ a j ≠ 0).card ∧
      ∀ I : Finset (Fin n), s₂ ≤ (I.filter fun j ↦ a j ≠ 0).card →
        t * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) ≤
          (rademacherSpreadSumCount p I.card k δ
            (fun idx : Fin I.card ↦ a (I.orderEmbOfFin rfl idx)) : ℝ)

/-- Membership characterization for `PaperLib.ProbabilityTheory.badSubvectorSet`. -/
theorem mem_badSubvectorSet_iff {p n k s₁ s₂ : ℕ} [NeZero p] {δ t : ℝ} {a : Fin n → ZMod p} :
    a ∈ badSubvectorSet p n k s₁ s₂ δ t ↔
      s₁ ≤ (Finset.univ.filter fun j ↦ a j ≠ 0).card ∧
        ∀ I : Finset (Fin n), s₂ ≤ (I.filter fun j ↦ a j ≠ 0).card →
          t * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) ≤
            (rademacherSpreadSumCount p I.card k δ
              (fun idx : Fin I.card ↦ a (I.orderEmbOfFin rfl idx)) : ℝ) := by
  simp [badSubvectorSet]

private lemma badSubvectorSet_eq_empty_of_lt {p n k s₁ s₂ : ℕ} [NeZero p] {δ t : ℝ}
    (hp0 : 0 < p) (hk : 1 ≤ k) (hs₂ : 1 ≤ s₂) (hs₂₁ : s₂ ≤ s₁) (ht0 : 0 < t)
    (hlt : (s₂ : ℝ) < (1 + δ) * (k : ℝ)) :
    badSubvectorSet p n k s₁ s₂ δ t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; rw [mem_badSubvectorSet_iff] at ha
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (hs₂₁.trans ha.1)
  have hIsupp : s₂ ≤ (I.filter fun j ↦ a j ≠ 0).card := by
    rw [Finset.filter_true_of_mem fun j hj ↦ (Finset.mem_filter.mp (hIsub hj)).2, hIcard]
  have hbound := ha.2 I hIsupp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hpos_lhs : 0 < t * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) := by
    rw [hIcard]; positivity
  have hcnt_pos : 0 < rademacherSpreadSumCount p I.card k δ
      (fun idx : Fin I.card ↦ a (I.orderEmbOfFin rfl idx)) := by
    exact_mod_cast lt_of_lt_of_le hpos_lhs hbound
  rw [rademacherSpreadSumCount_def, Finset.card_pos] at hcnt_pos
  obtain ⟨x, hx⟩ := hcnt_pos
  have hsp := (Finset.mem_filter.mp hx).2.2
  have himg_le : ((Finset.univ.image x.2).card : ℝ) ≤ (s₂ : ℝ) := by
    have h1 : (Finset.univ.image x.2).card ≤ I.card :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin I.card)
    have h2 : (Finset.univ.image x.2).card ≤ s₂ := h1.trans_eq hIcard
    exact_mod_cast h2
  linarith

private lemma badSubvectorSet_eq_empty_of_one_lt {p n k s₁ s₂ : ℕ} [NeZero p] {δ t : ℝ}
    (hp0 : 0 < p) (hk : 1 ≤ k) (hs₂ : 1 ≤ s₂) (hs₂₁ : s₂ ≤ s₁) (ht0 : 0 < t)
    (hδ1 : 1 < δ) :
    badSubvectorSet p n k s₁ s₂ δ t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; rw [mem_badSubvectorSet_iff] at ha
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (hs₂₁.trans ha.1)
  have hIsupp : s₂ ≤ (I.filter fun j ↦ a j ≠ 0).card := by
    rw [Finset.filter_true_of_mem fun j hj ↦ (Finset.mem_filter.mp (hIsub hj)).2, hIcard]
  have hbound := ha.2 I hIsupp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hpos_lhs : 0 < t * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) := by
    rw [hIcard]; positivity
  have hcnt_pos : 0 < rademacherSpreadSumCount p I.card k δ
      (fun idx : Fin I.card ↦ a (I.orderEmbOfFin rfl idx)) := by
    exact_mod_cast lt_of_lt_of_le hpos_lhs hbound
  rw [rademacherSpreadSumCount_def, Finset.card_pos] at hcnt_pos
  obtain ⟨x, hx⟩ := hcnt_pos
  have hsp := (Finset.mem_filter.mp hx).2.2
  have himg_le : ((Finset.univ.image x.2).card : ℝ) ≤ 2 * (k : ℝ) := by
    have h1 : (Finset.univ.image x.2).card ≤ 2 * k :=
      (Finset.card_image_le).trans_eq (by simp)
    exact_mod_cast h1
  nlinarith

private def uniqueCoords {L k : ℕ} (idx : Fin (2 * k) → Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun c ↦ (Finset.univ.filter fun r ↦ idx r = c).card = 1

private lemma card_uniqueCoords_ge {L k : ℕ} {δ : ℝ} (idx : Fin (2 * k) → Fin L)
    (hspread : (1 + δ) * (k : ℝ) ≤ ((Finset.univ.image idx).card : ℝ)) :
    2 * δ * (k : ℝ) ≤ ((uniqueCoords idx).card : ℝ) := by
  let img := Finset.univ.image idx
  let U := uniqueCoords idx
  let M := img \ U
  have hU_sub : U ⊆ img := by
    intro c hc
    have hcard1 : (Finset.univ.filter fun r ↦ idx r = c).card = 1 :=
      (Finset.mem_filter.mp hc).2
    obtain ⟨r, hr⟩ :=
      Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r ↦ idx r = c).card)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
  have hcard_img : img.card = U.card + M.card :=
    (Finset.card_sdiff_add_card_eq_card hU_sub).symm.trans (add_comm _ _)
  have hpart_univ : ∑ c ∈ img, (Finset.univ.filter fun r ↦ idx r = c).card = 2 * k := by
    have h1 : (Finset.univ : Finset (Fin (2 * k))).card =
        ∑ c ∈ img, (Finset.univ.filter fun r ↦ idx r = c).card :=
      Finset.card_eq_sum_card_fiberwise fun r _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ r)
    simpa using h1.symm
  have hsum_split :
      (∑ c ∈ U, (Finset.univ.filter fun r ↦ idx r = c).card) +
        ∑ c ∈ M, (Finset.univ.filter fun r ↦ idx r = c).card = 2 * k := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU_sub]
    exact hpart_univ
  have hU_sum : ∑ c ∈ U, (Finset.univ.filter fun r ↦ idx r = c).card = U.card := by
    calc ∑ c ∈ U, (Finset.univ.filter fun r ↦ idx r = c).card
        = ∑ _c ∈ U, 1 := Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ = U.card := by simp
  have hM_sum : 2 * M.card ≤ ∑ c ∈ M, (Finset.univ.filter fun r ↦ idx r = c).card := by
    calc 2 * M.card = ∑ _c ∈ M, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ M, (Finset.univ.filter fun r ↦ idx r = c).card := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          obtain ⟨hc_img, hc_notU⟩ := Finset.mem_sdiff.mp hc
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc_img
          have hpos : 1 ≤ (Finset.univ.filter fun r' ↦ idx r' = idx r).card :=
            Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
          have hne1 : (Finset.univ.filter fun r' ↦ idx r' = idx r).card ≠ 1 := fun h1 ↦
            hc_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          omega
  have h2k_ge : (U.card : ℝ) + 2 * (M.card : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show U.card + 2 * M.card ≤ 2 * k by omega)
  have himg_real : (img.card : ℝ) = (U.card : ℝ) + (M.card : ℝ) := by exact_mod_cast hcard_img
  linarith

private def goodOnSupport {p n : ℕ} [NeZero p] (k s₂ : ℕ) (δ t : ℝ) (I : Finset (Fin n)) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter fun a : Fin n → ZMod p ↦
    (∀ j : Fin n, a j ≠ 0 ↔ j ∈ I) ∧
      ∀ J : Finset (Fin n), J ⊆ I → s₂ ≤ J.card →
        t * ((2 : ℝ) ^ (2 * k) * (J.card : ℝ) ^ (2 * k)) / (p : ℝ) ≤
          (rademacherSpreadSumCount p J.card k δ
            (fun idx : Fin J.card ↦ a (J.orderEmbOfFin rfl idx)) : ℝ)

private lemma card_unique_tuple_at_le (L k : ℕ) (hk : 1 ≤ k) (c₀ : Fin L) :
    ((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin L))).filter fun x ↦
      c₀ ∈ uniqueCoords x.2).card ≤ (2 * k) * 2 ^ (2 * k) * (L - 1) ^ (2 * k - 1) := by
  let S_c :=
    (Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin L))).filter fun x ↦
      c₀ ∈ uniqueCoords x.2
  let Dom := Fin (2 * k) × (Fin (2 * k) → Bool) × (Fin (2 * k - 1) → {c : Fin L // c ≠ c₀})
  let build : Dom → (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin L) := fun d ↦
    (d.2.1, fun r ↦
      if h : r = d.1 then c₀
      else (d.2.2 ⟨if r.1 < d.1.1 then r.1 else r.1 - 1, by
        have hr := r.2; have hd := d.1.2; have hne : r.1 ≠ d.1.1 := Fin.val_ne_of_ne h
        by_cases hlt : r.1 < d.1.1 <;> simp [hlt] <;> omega⟩).1)
  have hsub : S_c ⊆ Finset.univ.image build := by
    intro x hx
    have huniq : (Finset.univ.filter fun r ↦ x.2 r = c₀).card = 1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp huniq
    have hmem : r₀ ∈ Finset.univ.filter fun r ↦ x.2 r = c₀ := by
      rw [hr₀]; exact Finset.mem_singleton_self r₀
    have hx_r₀ : x.2 r₀ = c₀ := (Finset.mem_filter.mp hmem).2
    have hx_ne {r : Fin (2 * k)} (hr : r ≠ r₀) : x.2 r ≠ c₀ := fun heq ↦
      hr (Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩))
    let idx' : Fin (2 * k - 1) → {c : Fin L // c ≠ c₀} := fun m ↦
      let r : Fin (2 * k) := ⟨if m.1 < r₀.1 then m.1 else m.1 + 1, by
        have hm := m.2; by_cases hlt : m.1 < r₀.1 <;> simp [hlt] <;> omega⟩
      have hr_ne : r ≠ r₀ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [r] at hv
        by_cases hlt : m.1 < r₀.1 <;> simp [hlt] at hv <;> omega
      ⟨x.2 r, hx_ne hr_ne⟩
    refine Finset.mem_image.mpr
      ⟨(r₀, x.1, idx'), Finset.mem_univ _, Prod.ext rfl (funext fun r ↦ ?_)⟩
    dsimp [build]; by_cases hr : r = r₀
    · simp only [hr, ↓reduceDIte, hx_r₀]
    · simp only [hr, ↓reduceDIte, idx']
      have hne : r.1 ≠ r₀.1 := Fin.val_ne_of_ne hr
      exact congrArg x.2 (Fin.ext (by simp only; split_ifs <;> omega))
  have hdom_card :
      (Finset.univ : Finset Dom).card = (2 * k) * 2 ^ (2 * k) * (L - 1) ^ (2 * k - 1) := by
    simp [Dom, Fintype.card_subtype_compl, mul_assoc]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hdom_card)

private lemma card_goodOnSupport_step {p n k s₂ : ℕ} [NeZero p] (hk : 1 ≤ k)
    {δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 < t) {I : Finset (Fin n)} (hIL : s₂ < I.card) :
    ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) ≤
      ((1 / δ) * (p : ℝ) / t) * (((I.card - 1 : ℕ) : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
        ((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) /
          (I.card : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let L := I.card
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Tup := (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin L)
  let spreadSet (v : Fin L → ZMod p) : Finset Tup :=
    Finset.univ.filter fun x ↦
      (∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * v (x.2 r) = 0) ∧
        (1 + δ) * (k : ℝ) ≤ ((Finset.univ.image x.2).card : ℝ)
  let vecOf (a : Fin n → ZMod p) : Fin L → ZMod p := fun c ↦ a (I.orderEmbOfFin rfl c)
  have hvec_spread (a : Fin n → ZMod p) (ha : a ∈ goodOnSupport k s₂ δ t I) :
      t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ) ≤ ((spreadSet (vecOf a)).card : ℝ) := by
    have h := (Finset.mem_filter.mp ha).2.2 I (Finset.Subset.refl I) (by omega)
    simpa [L, spreadSet, vecOf, rademacherSpreadSumCount_def] using h
  let extSet (j : Fin n) (g : Fin n → ZMod p) : Finset (ZMod p) :=
    Finset.univ.filter fun x ↦ Function.update g j x ∈ goodOnSupport k s₂ δ t I
  have hpart_j (j : Fin n) (hj : j ∈ I) (F : (Fin n → ZMod p) → ℝ) :
      ∑ a ∈ goodOnSupport k s₂ δ t I, F a =
        ∑ g ∈ goodOnSupport k s₂ δ t (I.erase j), ∑ x ∈ extSet j g, F (Function.update g j x) := by
    let proj : (Fin n → ZMod p) → (Fin n → ZMod p) := fun a ↦ Function.update a j 0
    have hproj_mem :
        ∀ a ∈ goodOnSupport k s₂ δ t I, proj a ∈ goodOnSupport k s₂ δ t (I.erase j) := by
      intro a ha; obtain ⟨hsupp, hsub⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_, fun J hJI hJs₂ ↦ ?_⟩
      · dsimp [proj]; rw [Function.update_apply]; split_ifs with hij
        · subst hij; simp
        · exact ⟨fun h ↦ Finset.mem_erase.mpr ⟨hij, (hsupp i).mp h⟩,
            fun h ↦ (hsupp i).mpr (Finset.mem_erase.mp h).2⟩
      · have hJ_notj : j ∉ J := fun hjJ ↦ (Finset.mem_erase.mp (hJI hjJ)).1 rfl
        have heq_vec : (fun idx : Fin J.card ↦ proj a (J.orderEmbOfFin rfl idx)) =
            (fun idx : Fin J.card ↦ a (J.orderEmbOfFin rfl idx)) := by
          ext idx; dsimp [proj]
          exact Function.update_of_ne
            (fun h ↦ hJ_notj (by rw [← h]; exact Finset.orderEmbOfFin_mem J rfl idx)) _ _
        rw [heq_vec]; exact hsub J (hJI.trans (Finset.erase_subset j I)) hJs₂
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) hproj_mem]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgj0 : g j = 0 := by
      by_contra hne
      exact (Finset.mem_erase.mp (((Finset.mem_filter.mp hg).2.1 j).mp hne)).1 rfl
    refine Finset.sum_bij (fun a _ ↦ a j)
      (fun a ha ↦ by
        obtain ⟨haI, hproj_eq⟩ := Finset.mem_filter.mp ha
        have hupd : Function.update g j (a j) = a := by
          rw [← hproj_eq]; ext i; dsimp [proj]; by_cases hij : i = j <;> simp [hij]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupd.symm ▸ haI⟩)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        obtain ⟨_, hp1⟩ := Finset.mem_filter.mp ha₁
        obtain ⟨_, hp2⟩ := Finset.mem_filter.mp ha₂
        ext i; by_cases hij : i = j
        · rw [hij, h]
        · have := congrFun (hp1.trans hp2.symm) i; simpa [proj, hij] using this)
      (fun x hx ↦ ⟨Function.update g j x,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, by
          ext i; dsimp [proj]; by_cases hij : i = j <;> simp [hij, hgj0]⟩,
        Function.update_self j x g⟩)
      (fun a ha ↦ by
        obtain ⟨haI, hproj_eq⟩ := Finset.mem_filter.mp ha
        have hupd : Function.update g j (a j) = a := by
          rw [← hproj_eq]; ext i; dsimp [proj]; by_cases hij : i = j <;> simp [hij]
        exact congrArg F hupd.symm)
  have hsingle_j (j : Fin n) (hj : j ∈ I) :
      ∑ a ∈ goodOnSupport k s₂ δ t I,
        (((spreadSet (vecOf a)).filter fun x ↦
          (I.orderIsoOfFin rfl).symm ⟨j, hj⟩ ∈ uniqueCoords x.2).card : ℝ) ≤
        ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ) *
          ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) := by
    rw [hpart_j j hj]
    let c₀ : Fin L := (I.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hc₀_emb : I.orderEmbOfFin rfl c₀ = j :=
      congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    let U_c₀ := (Finset.univ : Finset Tup).filter fun x ↦ c₀ ∈ uniqueCoords x.2
    have hg_bound (g : Fin n → ZMod p) :
        ∑ x ∈ extSet j g,
          (((spreadSet (vecOf (Function.update g j x))).filter fun y ↦
            c₀ ∈ uniqueCoords y.2).card : ℝ) ≤
          (2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1) := by
      have hnat_swap :
          ∑ x ∈ extSet j g,
            ((spreadSet (vecOf (Function.update g j x))).filter fun y ↦
              c₀ ∈ uniqueCoords y.2).card ≤
          ∑ y ∈ U_c₀, ((extSet j g).filter fun x ↦
            ∑ r : Fin (2 * k), (if y.1 r then (1 : ZMod p) else -1) *
              vecOf (Function.update g j x) (y.2 r) = 0).card := by
        simp only [Finset.card_filter, Finset.sum_filter, spreadSet, U_c₀]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hc : c₀ ∈ uniqueCoords y.2
        · simp only [hc, ↓reduceIte]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hp' :
              ∑ r : Fin (2 * k), (if y.1 r then (1 : ZMod p) else -1) *
                vecOf (Function.update g j x) (y.2 r) = 0
          · simp only [hp', true_and, ↓reduceIte]; split_ifs <;> omega
          · simp only [hp', false_and, ↓reduceIte, zero_le]
        · simp [hc]
      have hfiber_le1 (y : Tup) (hy : y ∈ U_c₀) :
          ((extSet j g).filter fun x ↦
            ∑ r : Fin (2 * k), (if y.1 r then (1 : ZMod p) else -1) *
              vecOf (Function.update g j x) (y.2 r) = 0).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x₁ hx₁ x₂ hx₂
        have heq1 := (Finset.mem_filter.mp hx₁).2; have heq2 := (Finset.mem_filter.mp hx₂).2
        have huniq : (Finset.univ.filter fun r ↦ y.2 r = c₀).card = 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
        obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp huniq
        have hmem : r₀ ∈ Finset.univ.filter fun r ↦ y.2 r = c₀ := by
          rw [hr₀]; exact Finset.mem_singleton_self r₀
        have hy_r₀ : y.2 r₀ = c₀ := (Finset.mem_filter.mp hmem).2
        have hy_ne {r : Fin (2 * k)} (hr : r ≠ r₀) : y.2 r ≠ c₀ := fun heq ↦
          hr (Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩))
        have hdiff_sum :
            ∑ r : Fin (2 * k), (if y.1 r then (1 : ZMod p) else -1) *
              (vecOf (Function.update g j x₁) (y.2 r) -
                vecOf (Function.update g j x₂) (y.2 r)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, heq1, heq2, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at hdiff_sum
        have hrest :
            ∑ r ∈ Finset.univ.erase r₀, (if y.1 r then (1 : ZMod p) else -1) *
              (vecOf (Function.update g j x₁) (y.2 r) -
                vecOf (Function.update g j x₂) (y.2 r)) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne_emb : I.orderEmbOfFin rfl (y.2 r) ≠ j := by
            rw [← hc₀_emb]
            exact (I.orderEmbOfFin rfl).injective.ne (hy_ne (Finset.mem_erase.mp hr).1)
          simp [vecOf, Function.update_of_ne hne_emb]
        rw [hrest, add_zero, hy_r₀] at hdiff_sum
        simp only [vecOf, hc₀_emb, Function.update_self] at hdiff_sum
        by_cases hb : y.1 r₀
        · simp only [hb, ↓reduceIte, one_mul] at hdiff_sum
          exact sub_eq_zero.mp hdiff_sum
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hdiff_sum
          exact sub_eq_zero.mp (neg_eq_zero.mp hdiff_sum)
      have hnat_bound :
          ∑ x ∈ extSet j g,
            ((spreadSet (vecOf (Function.update g j x))).filter fun y ↦
              c₀ ∈ uniqueCoords y.2).card ≤
          (2 * k) * 2 ^ (2 * k) * (L - 1) ^ (2 * k - 1) :=
        hnat_swap.trans ((Finset.sum_le_sum hfiber_le1).trans
          ((by simp : (∑ _y ∈ U_c₀, 1) = U_c₀.card).le.trans (card_unique_tuple_at_le L k hk c₀)))
      exact_mod_cast hnat_bound
    calc ∑ g ∈ goodOnSupport k s₂ δ t (I.erase j), ∑ x ∈ extSet j g,
          (((spreadSet (vecOf (Function.update g j x))).filter fun y ↦
            c₀ ∈ uniqueCoords y.2).card : ℝ)
        ≤ ∑ _g ∈ goodOnSupport k s₂ δ t (I.erase j),
            ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) :=
          Finset.sum_le_sum fun g _ ↦ hg_bound g
      _ = ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ) *
            ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) := by simp
  have hdouble :
      ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (2 * δ * (k : ℝ)) *
        (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ)) ≤
      (∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) *
        ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) := by
    have h_a_bound (a : Fin n → ZMod p) (ha : a ∈ goodOnSupport k s₂ δ t I) :
        (2 * δ * (k : ℝ)) * (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ)) ≤
          ∑ j ∈ I.attach, (((spreadSet (vecOf a)).filter fun x ↦
            (I.orderIsoOfFin rfl).symm j ∈ uniqueCoords x.2).card : ℝ) := by
      have hswap :
          (∑ j ∈ I.attach, (((spreadSet (vecOf a)).filter fun x ↦
            (I.orderIsoOfFin rfl).symm j ∈ uniqueCoords x.2).card : ℝ)) =
          ∑ x ∈ spreadSet (vecOf a), ((uniqueCoords x.2).card : ℝ) := by
        have h1 :
            ∑ j ∈ I.attach, ((spreadSet (vecOf a)).filter fun x ↦
              (I.orderIsoOfFin rfl).symm j ∈ uniqueCoords x.2).card =
            ∑ x ∈ spreadSet (vecOf a), (uniqueCoords x.2).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hbij :
              (∑ j ∈ I.attach, if (I.orderIsoOfFin rfl).symm j ∈ uniqueCoords x.2 then 1 else 0) =
              ∑ c ∈ (Finset.univ : Finset (Fin L)), if c ∈ uniqueCoords x.2 then 1 else 0 :=
            Finset.sum_bij (fun j _ ↦ (I.orderIsoOfFin rfl).symm j)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ (I.orderIsoOfFin rfl).symm.injective h)
              (fun c _ ↦ ⟨I.orderIsoOfFin rfl c, Finset.mem_univ _, by simp⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]; simp
        exact_mod_cast h1
      rw [hswap]
      calc (2 * δ * (k : ℝ)) * (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ))
          ≤ (2 * δ * (k : ℝ)) * ((spreadSet (vecOf a)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (hvec_spread a ha) (by positivity)
        _ = ∑ _x ∈ spreadSet (vecOf a), (2 * δ * (k : ℝ)) := by simp [mul_comm]
        _ ≤ ∑ x ∈ spreadSet (vecOf a), ((uniqueCoords x.2).card : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ card_uniqueCoords_ge x.2 (Finset.mem_filter.mp hx).2.2
    calc ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (2 * δ * (k : ℝ)) *
          (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ))
        = ∑ _a ∈ goodOnSupport k s₂ δ t I,
            (2 * δ * (k : ℝ)) *
              (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ)) := by
          simp [mul_assoc]
      _ ≤ ∑ a ∈ goodOnSupport k s₂ δ t I, ∑ j ∈ I.attach,
            (((spreadSet (vecOf a)).filter fun x ↦
              (I.orderIsoOfFin rfl).symm j ∈ uniqueCoords x.2).card : ℝ) :=
          Finset.sum_le_sum h_a_bound
      _ = ∑ j ∈ I.attach, ∑ a ∈ goodOnSupport k s₂ δ t I,
            (((spreadSet (vecOf a)).filter fun x ↦
              (I.orderIsoOfFin rfl).symm j ∈ uniqueCoords x.2).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ j ∈ I.attach, ((goodOnSupport (p := p) k s₂ δ t (I.erase j.1)).card : ℝ) *
            ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) :=
          Finset.sum_le_sum fun j _ ↦ hsingle_j j.1 j.2
      _ = (∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) *
            ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) := by
          rw [← Finset.sum_mul]; congr 1
          exact Finset.sum_attach I fun j ↦ ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)
  have hL_pow : (L : ℝ) ^ (2 * k) = (L : ℝ) ^ (2 * k - 1) * (L : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hcancel :
      ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (δ * t / (p : ℝ)) * (L : ℝ) ^ (2 * k - 1) ≤
        ((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) / (L : ℝ)) *
          ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]
    have hrearr1 :
        ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (2 * δ * (k : ℝ)) *
          (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ)) =
        ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (δ * t / (p : ℝ)) *
          (L : ℝ) ^ (2 * k - 1) * (L : ℝ) * ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k)) := by
      rw [hL_pow]; ring
    have hrearr2 :
        (∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) *
          ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k) * ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) =
        ((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) *
          ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) * ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k)) := by ring
    rw [hrearr1, hrearr2] at hdouble
    exact le_of_mul_le_mul_right hdouble (by positivity)
  change ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) ≤
    ((1 / δ) * (p : ℝ) / t) * (((L - 1 : ℕ) : ℝ) / (L : ℝ)) ^ (2 * k - 1) *
      ((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) / (L : ℝ))
  have h_rhs :
      ((1 / δ) * (p : ℝ) / t) * (((L - 1 : ℕ) : ℝ) / (L : ℝ)) ^ (2 * k - 1) *
        ((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) / (L : ℝ)) =
      (((1 / δ) * (p : ℝ) / t) *
        (((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) / (L : ℝ)) *
          ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1))) / (L : ℝ) ^ (2 * k - 1) := by
    rw [div_pow]; ring
  rw [h_rhs, le_div_iff₀ (pow_pos hL_pos _)]
  calc ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (L : ℝ) ^ (2 * k - 1)
      = ((1 / δ) * (p : ℝ) / t) *
          (((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) * (δ * t / (p : ℝ)) *
            (L : ℝ) ^ (2 * k - 1)) := by field_simp [hδ.ne', ht0.ne', hp_pos.ne']
    _ ≤ ((1 / δ) * (p : ℝ) / t) *
          (((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) / (L : ℝ)) *
            ((L - 1 : ℕ) : ℝ) ^ (2 * k - 1)) :=
        mul_le_mul_of_nonneg_left hcancel (by positivity)

private lemma card_goodOnSupport_le {p n k s₂ : ℕ} [NeZero p] (hk : 1 ≤ k) (hs₂ : 1 ≤ s₂)
    {δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 < t) :
    ∀ (u : ℕ) (I : Finset (Fin n)), I.card = s₂ + u →
      ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) ≤
        ((1 / δ) * (p : ℝ) / t) ^ u * ((s₂ : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ s₂
  | 0, I, hI => by
    simp only [Nat.add_zero] at hI
    rw [hI, pow_zero, one_mul, div_self (Nat.cast_ne_zero.mpr (by omega)), one_pow, one_mul]
    let e : (Fin n → ZMod p) → (Fin I.card → ZMod p) := fun a idx ↦ a (I.orderEmbOfFin rfl idx)
    have he_inj : Set.InjOn e ↑(goodOnSupport (p := p) k s₂ δ t I) := by
      intro a₁ ha₁ a₂ ha₂ h
      have hs1 := (Finset.mem_filter.mp ha₁).2.1; have hs2 := (Finset.mem_filter.mp ha₂).2.1
      ext j; by_cases hj : j ∈ I
      · obtain ⟨idx, hidx⟩ := (I.orderIsoOfFin rfl).surjective ⟨j, hj⟩
        have hj_eq : I.orderEmbOfFin rfl idx = j := congrArg Subtype.val hidx
        rw [← hj_eq]; exact congrFun h idx
      · have h1 : a₁ j = 0 := by by_contra hne; exact hj ((hs1 j).mp hne)
        have h2 : a₂ j = 0 := by by_contra hne; exact hj ((hs2 j).mp hne)
        rw [h1, h2]
    have hcard_le : (goodOnSupport (p := p) k s₂ δ t I).card ≤ p ^ s₂ := by
      calc (goodOnSupport (p := p) k s₂ δ t I).card
          = ((goodOnSupport (p := p) k s₂ δ t I).image e).card :=
            (Finset.card_image_of_injOn he_inj).symm
        _ ≤ (Finset.univ : Finset (Fin I.card → ZMod p)).card := Finset.card_le_univ _
        _ = p ^ s₂ := by simp [ZMod.card, hI]
    exact_mod_cast hcard_le
  | u + 1, I, hI => by
    have hIL : s₂ < I.card := by omega
    have hL_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL1_pos : (0 : ℝ) < ((I.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have havg :
        (∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) / (I.card : ℝ) ≤
          ((1 / δ) * (p : ℝ) / t) ^ u * ((s₂ : ℝ) / ((I.card - 1 : ℕ) : ℝ)) ^ (2 * k - 1) *
            (p : ℝ) ^ s₂ := by
      rw [div_le_iff₀ hL_pos]
      calc ∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)
          ≤ ∑ j ∈ I, (((1 / δ) * (p : ℝ) / t) ^ u *
              ((s₂ : ℝ) / ((I.erase j).card : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ s₂) :=
            Finset.sum_le_sum fun j hj ↦
              card_goodOnSupport_le hk hs₂ hδ ht0 u (I.erase j)
                (by rw [Finset.card_erase_of_mem hj]; omega)
        _ = (((1 / δ) * (p : ℝ) / t) ^ u *
              ((s₂ : ℝ) / ((I.card - 1 : ℕ) : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ s₂) *
              (I.card : ℝ) := by
            have heq : ∑ j ∈ I, (((1 / δ) * (p : ℝ) / t) ^ u *
                ((s₂ : ℝ) / ((I.erase j).card : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ s₂) =
                ∑ _j ∈ I, (((1 / δ) * (p : ℝ) / t) ^ u *
                ((s₂ : ℝ) / ((I.card - 1 : ℕ) : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ s₂) :=
              Finset.sum_congr rfl fun j hj ↦ by rw [Finset.card_erase_of_mem hj]
            rw [heq]; simp [mul_comm]
    have htel :
        (((I.card - 1 : ℕ) : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
          ((s₂ : ℝ) / ((I.card - 1 : ℕ) : ℝ)) ^ (2 * k - 1) =
        ((s₂ : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) := by
      rw [← mul_pow]; congr 1; field_simp [hL1_pos.ne', hL_pos.ne']
    calc ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ)
        ≤ ((1 / δ) * (p : ℝ) / t) * (((I.card - 1 : ℕ) : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
            ((∑ j ∈ I, ((goodOnSupport (p := p) k s₂ δ t (I.erase j)).card : ℝ)) /
              (I.card : ℝ)) :=
          card_goodOnSupport_step hk hδ ht0 hIL
      _ ≤ ((1 / δ) * (p : ℝ) / t) * (((I.card - 1 : ℕ) : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
            (((1 / δ) * (p : ℝ) / t) ^ u * ((s₂ : ℝ) / ((I.card - 1 : ℕ) : ℝ)) ^ (2 * k - 1) *
              (p : ℝ) ^ s₂) := by gcongr
      _ = ((1 / δ) * (p : ℝ) / t) ^ (u + 1) *
            ((((I.card - 1 : ℕ) : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
              ((s₂ : ℝ) / ((I.card - 1 : ℕ) : ℝ)) ^ (2 * k - 1)) * (p : ℝ) ^ s₂ := by
          rw [pow_succ']; ring
      _ = ((1 / δ) * (p : ℝ) / t) ^ (u + 1) *
            ((s₂ : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ s₂ := by
          rw [htel]

/-- **Sequential peeling bound on structured subvectors**: for `p ≥ 1`, `δ > 0`, `1 ≤ k`,
`1 ≤ s₂ ≤ s₁ ≤ n`, and `1 ≤ t ≤ p`, the number of vectors in `badSubvectorSet p n k s₁ s₂ δ t` is
at most `(2 / δ) ^ n * (s₂ / s₁) ^ (2 * k - 1) * p ^ n * t ^ (-n + s₂)`. -/
theorem card_badSubvectorSet_le {p n k s₁ s₂ : ℕ} [NeZero p] {δ t : ℝ}
    (hδ : 0 < δ) (hk : 1 ≤ k) (hs₂ : 1 ≤ s₂) (hs₂₁ : s₂ ≤ s₁)
    (hs₁n : s₁ ≤ n) (ht1 : 1 ≤ t) (htp : t ≤ (p : ℝ)) :
    ((badSubvectorSet p n k s₁ s₂ δ t).card : ℝ) ≤
      (2 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
        t ^ (-(n : ℤ) + (s₂ : ℤ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
  by_cases hδ1 : 1 < δ
  · rw [badSubvectorSet_eq_empty_of_one_lt (NeZero.pos p) hk hs₂ hs₂₁ ht_pos hδ1,
      Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hδ1
    by_cases hlt : (s₂ : ℝ) < (1 + δ) * (k : ℝ)
    · rw [badSubvectorSet_eq_empty_of_lt (NeZero.pos p) hk hs₂ hs₂₁ ht_pos hlt,
        Finset.card_empty, Nat.cast_zero]
      positivity
    · let Supps := (Finset.univ : Finset (Fin n)).powerset.filter fun I ↦ s₁ ≤ I.card
      have hsub : badSubvectorSet p n k s₁ s₂ δ t ⊆ Supps.biUnion (goodOnSupport k s₂ δ t) := by
        intro a ha; rw [mem_badSubvectorSet_iff] at ha
        let I := Finset.univ.filter fun j : Fin n ↦ a j ≠ 0
        refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.subset_univ _), ha.1⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by simp [I], fun J hJI hJs₂ ↦ ?_⟩
        have hJ_filt : s₂ ≤ (J.filter fun j ↦ a j ≠ 0).card := by
          rw [Finset.filter_true_of_mem fun j hj ↦ (Finset.mem_filter.mp (hJI hj)).2]; exact hJs₂
        exact ha.2 J hJ_filt
      have hpt_ge1 : 1 ≤ (p : ℝ) / t := (one_le_div ht_pos).mpr htp
      have hinvδ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
      have hI_bound (I : Finset (Fin n)) (hI : I ∈ Supps) :
          ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) ≤
            (1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
              t ^ (-(n : ℤ) + (s₂ : ℤ)) := by
        have hs₁I : s₁ ≤ I.card := (Finset.mem_filter.mp hI).2
        have hIn : I.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        let u := I.card - s₂
        have hIu : I.card = s₂ + u := (Nat.add_sub_of_le (hs₂₁.trans hs₁I)).symm
        have hbase := card_goodOnSupport_le (p := p) hk hs₂ hδ ht_pos u I hIu
        have hinvδ : (1 / δ) ^ u ≤ (1 / δ) ^ n := pow_le_pow_right₀ hinvδ_ge1 (by omega)
        have hratio : ((s₂ : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) ≤
            ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) := by gcongr
        have hpt_pow : ((p : ℝ) / t) ^ u * (p : ℝ) ^ s₂ ≤
            (p : ℝ) ^ n * t ^ (-(n : ℤ) + (s₂ : ℤ)) := by
          have h1 : ((p : ℝ) / t) ^ u ≤ ((p : ℝ) / t) ^ (n - s₂) :=
            pow_le_pow_right₀ hpt_ge1 (by omega)
          have h2 : ((p : ℝ) / t) ^ (n - s₂) * (p : ℝ) ^ s₂ =
              (p : ℝ) ^ n * t ^ (-(n : ℤ) + (s₂ : ℤ)) := by
            have hexp : -(n : ℤ) + (s₂ : ℤ) = -((n - s₂ : ℕ) : ℤ) := by omega
            have hpn : (p : ℝ) ^ (n - s₂) * (p : ℝ) ^ s₂ = (p : ℝ) ^ n := by
              rw [← pow_add, Nat.sub_add_cancel (hs₂₁.trans hs₁n)]
            rw [hexp, zpow_neg, zpow_natCast, div_pow, ← hpn]; ring
          calc ((p : ℝ) / t) ^ u * (p : ℝ) ^ s₂
              ≤ ((p : ℝ) / t) ^ (n - s₂) * (p : ℝ) ^ s₂ :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg hp_pos.le _)
            _ = (p : ℝ) ^ n * t ^ (-(n : ℤ) + (s₂ : ℤ)) := h2
        calc ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ)
            ≤ ((1 / δ) * (p : ℝ) / t) ^ u * ((s₂ : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
                (p : ℝ) ^ s₂ :=
              hbase
          _ = (1 / δ) ^ u * ((s₂ : ℝ) / (I.card : ℝ)) ^ (2 * k - 1) *
                (((p : ℝ) / t) ^ u * (p : ℝ) ^ s₂) := by rw [mul_div_assoc, mul_pow]; ring
          _ ≤ (1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) *
                ((p : ℝ) ^ n * t ^ (-(n : ℤ) + (s₂ : ℤ))) := by gcongr
          _ = (1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
                t ^ (-(n : ℤ) + (s₂ : ℤ)) := by ring
      have hcard_real : ((badSubvectorSet p n k s₁ s₂ δ t).card : ℝ) ≤
          ∑ I ∈ Supps, ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hSupps_card : (Supps.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : Supps.card ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
          Finset.card_filter_le _ _
        rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      calc ((badSubvectorSet p n k s₁ s₂ δ t).card : ℝ)
          ≤ ∑ I ∈ Supps, ((goodOnSupport (p := p) k s₂ δ t I).card : ℝ) := hcard_real
        _ ≤ ∑ _I ∈ Supps, ((1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
              t ^ (-(n : ℤ) + (s₂ : ℤ))) := Finset.sum_le_sum hI_bound
        _ = (Supps.card : ℝ) * ((1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) *
              (p : ℝ) ^ n * t ^ (-(n : ℤ) + (s₂ : ℤ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ n * ((1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
              t ^ (-(n : ℤ) + (s₂ : ℤ))) := by gcongr
        _ = (2 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
              t ^ (-(n : ℤ) + (s₂ : ℤ)) := by
            have h2δ : (2 : ℝ) ^ n * (1 / δ) ^ n = (2 / δ) ^ n := by rw [← mul_pow, mul_one_div]
            calc (2 : ℝ) ^ n * ((1 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
                    t ^ (-(n : ℤ) + (s₂ : ℤ)))
                = ((2 : ℝ) ^ n * (1 / δ) ^ n) * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) *
                    (p : ℝ) ^ n * t ^ (-(n : ℤ) + (s₂ : ℤ)) := by ring
              _ = (2 / δ) ^ n * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k - 1) * (p : ℝ) ^ n *
                    t ^ (-(n : ℤ) + (s₂ : ℤ)) := by rw [h2δ]

end BadSubvectorCounting

end PaperLib.ProbabilityTheory
