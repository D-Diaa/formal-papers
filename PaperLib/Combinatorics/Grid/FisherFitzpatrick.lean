module

public import PaperLib.Combinatorics.Grid.DiagWalkSeq

/-!
# The Fisher--Fitzpatrick Theorem for Square Grid Graphs

This module proves the Fisher--Fitzpatrick lower bound and exact evaluation of the isometric path
number $\mathrm{ip}(\Gamma_{k, k}) = \lceil 2k / 3 \rceil = (2k + 2) / 3$ for finite square grid
graphs `Combinatorics.Grid.rectGridGraph` $k$ $k$ (and equivalently the Cartesian box product
`SimpleGraph.boxProd` of `SimpleGraph.pathGraph` $k$ with itself), building on the two-sweep
diagonal representation in `PaperLib.Combinatorics.Grid.DiagWalkSeq`.

## Main declarations

- `Combinatorics.Grid.card_union_monotonePP_monotonePM_le`: the Fisher--Fitzpatrick union bound
  for $p$ $(+, +)$-monotone walks and $q$ $(+, -)$-monotone walks with $p + q < k$.
- `Combinatorics.Grid.le_isometricPathNum_rectGridGraph_square`,
  `Combinatorics.Grid.isometricPathNum_rectGridGraph_square`,
  `Combinatorics.Grid.isometricPathNum_boxProd_pathGraph_self`,
  `Combinatorics.Grid.isometricPathNum_rectGridGraph_four`,
  `Combinatorics.Grid.isometricPathNum_rectGridGraph_five`: unconditional Fisher--Fitzpatrick
  lower bound, exact formula on square grids and self box products of path graphs, and concrete
  nontrivial witnesses.
-/

@[expose] public section

namespace Combinatorics.Grid

section ExcursionIntersection

private def revDiagSupport (k : ℕ) (g : DiagWalkSeq k) : Finset (Fin k × Fin k) :=
  (diagSupport k g).map (rectGridRowRevIso k k).toEquiv.toEmbedding

private lemma mem_revDiagSupport {k : ℕ} (g : DiagWalkSeq k) (rc : Fin k × Fin k) :
    rc ∈ revDiagSupport k g ↔
      g.toFun ((Fin.rev rc.1).val + rc.2.val) = ((Fin.rev rc.1).val : ℤ) - rc.2.val := by
  simp only [revDiagSupport, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    mem_diagSupport]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ by simpa [rectGridRowRevIso_apply] using hx,
    fun h ↦ ⟨rectGridRowRevIso k k rc, by simpa [rectGridRowRevIso_apply] using h, by ext <;> simp⟩⟩

private def revMiddleBand (k q : ℕ) : Finset (Fin k × Fin k) :=
  (middleBand k q).map (rectGridRowRevIso k k).toEquiv.toEmbedding

private lemma mem_revMiddleBand {k q : ℕ} (rc : Fin k × Fin k) :
    rc ∈ revMiddleBand k q ↔
      q - 1 ≤ (Fin.rev rc.1).val + rc.2.val ∧
        (Fin.rev rc.1).val + rc.2.val ≤ 2 * k - 1 - q := by
  simp only [revMiddleBand, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    mem_middleBand]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ by simpa [rectGridRowRevIso_apply] using hx,
    fun h ↦ ⟨rectGridRowRevIso k k rc, by simpa [rectGridRowRevIso_apply] using h, by ext <;> simp⟩⟩

private lemma compl_middleBand_subset_revMiddleBand {k p q : ℕ} (hpq : p + q < k)
    {rc : Fin k × Fin k} (hrc : rc ∉ middleBand k p) : rc ∈ revMiddleBand k q := by
  rw [mem_middleBand] at hrc; rw [mem_revMiddleBand, Fin.val_rev]
  have h1 := rc.1.isLt; have h2 := rc.2.isLt; omega

private lemma compl_revMiddleBand_subset_middleBand {k p q : ℕ} (hpq : p + q < k)
    {rc : Fin k × Fin k} (hrc : rc ∉ revMiddleBand k q) : rc ∈ middleBand k p := by
  rw [mem_revMiddleBand, Fin.val_rev] at hrc; rw [mem_middleBand]
  have h1 := rc.1.isLt; have h2 := rc.2.isLt; omega

private lemma exists_eq_of_abs_step_le_one (h : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → |h (t + 1) - h t| ≤ 1) (M : ℤ)
    (hstart : h a ≤ M ∧ M ≤ h b ∨ h b ≤ M ∧ M ≤ h a) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ h t = M := by
  have hd : ∀ d a' b' : ℕ, b' - a' = d → a' ≤ b' →
      (∀ t, a' ≤ t → t < b' → |h (t + 1) - h t| ≤ 1) →
      (h a' ≤ M ∧ M ≤ h b' ∨ h b' ≤ M ∧ M ≤ h a') → ∃ t, a' ≤ t ∧ t ≤ b' ∧ h t = M := by
    intro d; induction d with
    | zero =>
      intro a' b' hdiff _ _ hm
      have heq : a' = b' := by omega
      subst heq; exact ⟨a', le_rfl, le_rfl, by omega⟩
    | succ d ih =>
      intro a' b' hdiff hle hst hm
      by_cases hMa : h a' = M
      · exact ⟨a', le_rfl, hle, hMa⟩
      · have hs0 := hst a' le_rfl (by omega); rw [abs_le] at hs0
        have hm' : h (a' + 1) ≤ M ∧ M ≤ h b' ∨ h b' ≤ M ∧ M ≤ h (a' + 1) := by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        obtain ⟨t, ht1, ht2, hteq⟩ :=
          ih (a' + 1) b' (by omega) (by omega) (fun t ht1 ht2 ↦ hst t (by omega) ht2) hm'
        exact ⟨t, by omega, ht2, hteq⟩
  exact hd (b - a) a b rfl hab hstep hstart

private def revDiagCell {k : ℕ} (hk : 0 < k) (g : DiagWalkSeq k) (t : ℕ) : Fin k × Fin k :=
  if ht : t ≤ 2 * k - 2 then
    have hb := g.abs_le_diagBound t ht
    rectGridRowRevIso k k
      (⟨Int.toNat (((t : ℤ) + g.toFun t) / 2), by rw [diagBound_def, abs_le, min_def] at hb; omega⟩,
       ⟨Int.toNat (((t : ℤ) - g.toFun t) / 2), by rw [diagBound_def, abs_le, min_def] at hb; omega⟩)
  else (⟨0, hk⟩, ⟨0, hk⟩)

private lemma revDiagCell_props {k : ℕ} (hk : 0 < k) (g : DiagWalkSeq k) {t : ℕ}
    (ht : t ≤ 2 * k - 2) :
    let x := revDiagCell hk g t
    x ∈ revDiagSupport k g ∧ (Fin.rev x.1).val + x.2.val = t ∧
      (x.1.val : ℤ) - x.2.val = (k - 1 : ℤ) - t ∧
      ((x.1.val + x.2.val : ℕ) : ℤ) = (k - 1 : ℤ) - g.toFun t := by
  have hb := g.abs_le_diagBound t ht; obtain ⟨r, hr⟩ := g.stepParity.1 t ht
  rw [diagBound_def, abs_le, min_def] at hb
  simp only [revDiagCell, ht, ↓reduceDIte, rectGridRowRevIso_apply]
  have hrRev : Int.toNat (((t : ℤ) + g.toFun t) / 2) < k := by omega
  have hc : Int.toNat (((t : ℤ) - g.toFun t) / 2) < k := by omega
  have hsum_rev : (Fin.rev (Fin.rev ⟨Int.toNat (((t : ℤ) + g.toFun t) / 2), hrRev⟩)).val +
      (⟨Int.toNat (((t : ℤ) - g.toFun t) / 2), hc⟩ : Fin k).val = t := by
    simp only [Fin.rev_rev]; omega
  have hdiff_rev : ((Fin.rev (Fin.rev ⟨Int.toNat (((t : ℤ) + g.toFun t) / 2), hrRev⟩)).val : ℤ) -
      (⟨Int.toNat (((t : ℤ) - g.toFun t) / 2), hc⟩ : Fin k).val = g.toFun t := by
    simp only [Fin.rev_rev]; omega
  refine ⟨(mem_revDiagSupport g _).mpr (by rw [hsum_rev, hdiff_rev]), hsum_rev, ?_, ?_⟩ <;>
    · simp only [Fin.val_rev]; omega

private def diagPotential {k : ℕ} (hk : 0 < k) (f g : DiagWalkSeq k) (t : ℕ) : ℤ :=
  (k - 1 : ℤ) - t - f.toFun ((revDiagCell hk g t).1.val + (revDiagCell hk g t).2.val)

private lemma diagPotential_eq_zero_iff {k : ℕ} (hk : 0 < k) (f g : DiagWalkSeq k) {t : ℕ}
    (ht : t ≤ 2 * k - 2) :
    diagPotential hk f g t = 0 ↔ revDiagCell hk g t ∈ diagSupport k f := by
  have h := (revDiagCell_props hk g ht).2.2.1; rw [diagPotential, mem_diagSupport, h]; omega

private lemma diagPotential_even {k : ℕ} (hk : 0 < k) (f g : DiagWalkSeq k) {t : ℕ}
    (ht : t ≤ 2 * k - 2) : Even (diagPotential hk f g t) := by
  have h := (revDiagCell_props hk g ht).2.2.1
  have hsum : (revDiagCell hk g t).1.val + (revDiagCell hk g t).2.val ≤ 2 * k - 2 := by
    have h1 := (revDiagCell hk g t).1.isLt; have h2 := (revDiagCell hk g t).2.isLt; omega
  obtain ⟨r, hr⟩ := f.stepParity.1 _ hsum
  exact ⟨((revDiagCell hk g t).1.val : ℤ) - r, by rw [diagPotential]; omega⟩

private lemma diagPotential_step {k : ℕ} (hk : 0 < k) (f g : DiagWalkSeq k) {t : ℕ}
    (ht : t < 2 * k - 2) :
    diagPotential hk f g (t + 1) ≤ diagPotential hk f g t ∧
      diagPotential hk f g t - 2 ≤ diagPotential hk f g (t + 1) := by
  have h1 := (revDiagCell_props hk g (by omega : t ≤ 2 * k - 2)).2.2.2
  have h2 := (revDiagCell_props hk g (by omega : t + 1 ≤ 2 * k - 2)).2.2.2
  have hdg := g.stepParity.2 t ht; rw [abs_eq zero_le_one] at hdg
  set u₁ := (revDiagCell hk g t).1.val + (revDiagCell hk g t).2.val
  set u₂ := (revDiagCell hk g (t + 1)).1.val + (revDiagCell hk g (t + 1)).2.val
  have hu₁ : u₁ ≤ 2 * k - 2 := by
    have a := (revDiagCell hk g t).1.isLt; have b := (revDiagCell hk g t).2.isLt; omega
  have hu₂ : u₂ ≤ 2 * k - 2 := by
    have a := (revDiagCell hk g (t + 1)).1.isLt; have b := (revDiagCell hk g (t + 1)).2.isLt; omega
  have hdiff : |f.toFun u₂ - f.toFun u₁| = 1 := by
    rcases hdg with hg1 | hg2
    · have hu : u₁ = u₂ + 1 := by omega
      rw [hu]; have hdf := f.stepParity.2 u₂ (by omega); rw [abs_eq zero_le_one] at hdf ⊢; omega
    · have hu : u₂ = u₁ + 1 := by omega
      rw [hu]; exact f.stepParity.2 u₁ (by omega)
  rw [abs_eq zero_le_one] at hdiff
  change ((k - 1 : ℤ) - (t + 1 : ℕ) - f.toFun u₂) ≤ (k - 1 : ℤ) - t - f.toFun u₁ ∧
    (k - 1 : ℤ) - t - f.toFun u₁ - 2 ≤ (k - 1 : ℤ) - (t + 1 : ℕ) - f.toFun u₂
  omega

private lemma diagPotential_antitone {k : ℕ} (hk : 0 < k) (f g : DiagWalkSeq k)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * k - 2) :
    diagPotential hk f g b ≤ diagPotential hk f g a := by
  have hstep : ∀ d, a + d ≤ 2 * k - 2 → diagPotential hk f g (a + d) ≤ diagPotential hk f g a := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd; rw [show a + (d + 1) = a + d + 1 by omega]
      exact (diagPotential_step hk f g (t := a + d) (by omega)).1.trans (ih (by omega))
  have hsub := hstep (b - a) (by omega)
  rwa [show a + (b - a) = b by omega] at hsub

private lemma excursion_same_boundary {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (hpk : p < k)
    (g : DiagWalkSeq k) {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ 2 * k - 2)
    (hma : revDiagCell hk g a ∈ middleBand k p) (hmb : revDiagCell hk g b ∈ middleBand k p)
    (hmid : ∀ t, a < t → t < b → revDiagCell hk g t ∉ middleBand k p) :
    (revDiagCell hk g a).1.val + (revDiagCell hk g a).2.val =
      (revDiagCell hk g b).1.val + (revDiagCell hk g b).2.val := by
  have ha_out := hmid (a + 1) (by omega) (by omega)
  have hb_out := hmid (b - 1) (by omega) (by omega)
  have ha_p := (revDiagCell_props hk g (by omega : a ≤ 2 * k - 2)).2.2.2
  have ha1_p := (revDiagCell_props hk g (by omega : a + 1 ≤ 2 * k - 2)).2.2.2
  have hb1_p := (revDiagCell_props hk g (by omega : b - 1 ≤ 2 * k - 2)).2.2.2
  have hb_p := (revDiagCell_props hk g hb).2.2.2
  have hg1 := g.stepParity.2 a (by omega); have hg2 := g.stepParity.2 (b - 1) (by omega)
  rw [show (b - 1) + 1 = b by omega, abs_eq zero_le_one] at hg2; rw [abs_eq zero_le_one] at hg1
  rw [mem_middleBand] at hma hmb ha_out hb_out
  set ua := (revDiagCell hk g a).1.val + (revDiagCell hk g a).2.val
  set ub := (revDiagCell hk g b).1.val + (revDiagCell hk g b).2.val
  have hstay : ∀ (P : ℕ → Prop),
      (∀ t, a + 1 ≤ t → t < b - 1 → P ((revDiagCell hk g t).1.val + (revDiagCell hk g t).2.val) →
        revDiagCell hk g (t + 1) ∉ middleBand k p →
        P ((revDiagCell hk g (t + 1)).1.val + (revDiagCell hk g (t + 1)).2.val)) →
      P ((revDiagCell hk g (a + 1)).1.val + (revDiagCell hk g (a + 1)).2.val) →
      P ((revDiagCell hk g (b - 1)).1.val + (revDiagCell hk g (b - 1)).2.val) := by
    intro P hstep h0
    have hind : ∀ m, a + 1 + m ≤ b - 1 →
        P ((revDiagCell hk g (a + 1 + m)).1.val + (revDiagCell hk g (a + 1 + m)).2.val) := by
      intro m; induction m with
      | zero => intro _; exact h0
      | succ m ihm =>
        intro hm; rw [show a + 1 + (m + 1) = a + 1 + m + 1 by omega]
        exact hstep (a + 1 + m) (by omega) (by omega) (ihm (by omega))
          (hmid (a + 1 + m + 1) (by omega) (by omega))
    have hres := hind (b - 1 - (a + 1)) (by omega)
    rwa [show a + 1 + (b - 1 - (a + 1)) = b - 1 by omega] at hres
  have step_prop : ∀ t, a + 1 ≤ t → t < b - 1 →
      |((revDiagCell hk g t).1.val : ℤ) + (revDiagCell hk g t).2.val -
        (((revDiagCell hk g (t + 1)).1.val : ℤ) + (revDiagCell hk g (t + 1)).2.val)| ≤ 1 := by
    intro t ht1 ht2
    have p1 := (revDiagCell_props hk g (by omega : t ≤ 2 * k - 2)).2.2.2
    have p2 := (revDiagCell_props hk g (by omega : t + 1 ≤ 2 * k - 2)).2.2.2
    have hd := g.stepParity.2 t (by omega); rw [abs_eq zero_le_one] at hd; rw [abs_le]; omega
  rcases (by omega : ua = p - 1 ∨ ua = 2 * k - 1 - p) with hlo | hhi
  · have hbm := hstay (· < p - 1) (fun t ht1 ht2 hpt hmt ↦ by
      have hs := step_prop t ht1 ht2; rw [abs_le] at hs; rw [mem_middleBand] at hmt
      omega) (by omega)
    omega
  · have hbm := hstay (2 * k - 1 - p < ·) (fun t ht1 ht2 hpt hmt ↦ by
      have hs := step_prop t ht1 ht2; rw [abs_le] at hs; rw [mem_middleBand] at hmt
      omega) (by omega)
    omega

private def excursionSet {k p : ℕ} (hk : 0 < k) (P' : Fin p → DiagWalkSeq k)
    (g : DiagWalkSeq k) (a b : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i : Fin p ↦
    0 < diagPotential hk (P' i) g a ∧ diagPotential hk (P' i) g b < 0 ∧
    ∀ t, a ≤ t → t ≤ b → revDiagCell hk g t ∈ middleBand k p → diagPotential hk (P' i) g t ≠ 0

private lemma mem_excursionSet {k p : ℕ} (hk : 0 < k) (P' : Fin p → DiagWalkSeq k)
    (g : DiagWalkSeq k) (a b : ℕ) (i : Fin p) :
    i ∈ excursionSet hk P' g a b ↔
      0 < diagPotential hk (P' i) g a ∧ diagPotential hk (P' i) g b < 0 ∧
      ∀ t, a ≤ t → t ≤ b → revDiagCell hk g t ∈ middleBand k p →
        diagPotential hk (P' i) g t ≠ 0 := by simp [excursionSet]

private lemma excursion_card_le {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (hpk : p < k)
    (P' : Fin p → DiagWalkSeq k)
    (hPspace : ∀ i j : Fin p, i < j → ∀ u ≤ 2 * k - 2, (p : ℤ) - 1 ≤ diagBound k u →
      (P' i).toFun u + 2 ≤ (P' j).toFun u)
    (g : DiagWalkSeq k) (a₀ b₀ : ℕ) (ha₀ : a₀ ≤ b₀) (hb₀ : b₀ ≤ 2 * k - 2)
    (hma₀ : revDiagCell hk g a₀ ∈ middleBand k p) (hmb₀ : revDiagCell hk g b₀ ∈ middleBand k p) :
    (excursionSet hk P' g a₀ b₀).card ≤
      ((Finset.Ico a₀ b₀).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p).card := by
  have hstrong : ∀ d a b : ℕ, b - a = d → a ≤ b → b ≤ 2 * k - 2 →
      revDiagCell hk g a ∈ middleBand k p → revDiagCell hk g b ∈ middleBand k p →
      (excursionSet hk P' g a b).card ≤
        ((Finset.Ico a b).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p).card := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hdiff hab hb hma hmb
      by_cases hab_eq : a = b
      · subst hab_eq
        have hemp : excursionSet hk P' g a a = ∅ := by
          ext i; rw [mem_excursionSet]; simp only [Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2, _⟩; omega
        rw [hemp]; simp
      by_cases hsplit : ∃ c, a < c ∧ c < b ∧ revDiagCell hk g c ∈ middleBand k p
      · obtain ⟨c, hac, hcb, hmc⟩ := hsplit
        have hTsub : excursionSet hk P' g a b ⊆
            excursionSet hk P' g a c ∪ excursionSet hk P' g c b := fun i hi ↦ by
          rw [Finset.mem_union, mem_excursionSet, mem_excursionSet]
          rcases (mem_excursionSet hk P' g a b i).mp hi with ⟨ha_pos, hb_neg, hno⟩
          rcases lt_or_gt_of_ne (hno c (le_of_lt hac) (le_of_lt hcb) hmc) with hc_neg | hc_pos
          · exact Or.inl ⟨ha_pos, hc_neg, fun t ht1 ht2 ↦ hno t ht1 (ht2.trans (le_of_lt hcb))⟩
          · exact Or.inr ⟨hc_pos, hb_neg, fun t ht1 ht2 ↦ hno t ((le_of_lt hac).trans ht1) ht2⟩
        have ih1 := ih (c - a) (by omega) a c rfl (le_of_lt hac) (by omega) hma hmc
        have ih2 := ih (b - c) (by omega) c b rfl (le_of_lt hcb) hb hmc hmb
        have hE : ((Finset.Ico a c).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p).card +
            ((Finset.Ico c b).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p).card =
            ((Finset.Ico a b).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p).card := by
          rw [← Finset.card_union_of_disjoint ((Finset.Ico_disjoint_Ico_consecutive a c b).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← Finset.filter_union,
            Finset.Ico_union_Ico_eq_Ico (le_of_lt hac) (le_of_lt hcb)]
        exact (Finset.card_le_card hTsub).trans ((Finset.card_union_le _ _).trans (by omega))
      · push Not at hsplit
        by_cases hba1 : b = a + 1
        · subst hba1
          have hemp : excursionSet hk P' g a (a + 1) = ∅ := by
            ext i; rw [mem_excursionSet]; simp only [Finset.notMem_empty, iff_false]
            rintro ⟨h1, h2, _⟩
            have hst := (diagPotential_step hk (P' i) g (by omega : a < 2 * k - 2)).2
            obtain ⟨r1, hr1⟩ := diagPotential_even hk (P' i) g (by omega : a ≤ 2 * k - 2); omega
          rw [hemp]; simp
        have hE_ge : b - a - 1 ≤
            ((Finset.Ico a b).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p).card := by
          have hsub : Finset.Ico (a + 1) b ⊆
              (Finset.Ico a b).filter fun t ↦ revDiagCell hk g t ∉ middleBand k p := fun t ht ↦ by
            have ht' := Finset.mem_Ico.mp ht
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, ht'.2⟩, hsplit t ht'.1 ht'.2⟩
          have hc := Finset.card_le_card hsub; rw [Nat.card_Ico] at hc; omega
        have hua_ub := excursion_same_boundary hk hp hpk g (by omega) hb hma hmb hsplit
        set ua := (revDiagCell hk g a).1.val + (revDiagCell hk g a).2.val
        have hua_le : ua ≤ 2 * k - 2 := by
          have c1 := (revDiagCell hk g a).1.isLt; have c2 := (revDiagCell hk g a).2.isLt; omega
        have hBa : (p : ℤ) - 1 ≤ diagBound k ua := diagBound_ge_of_mem_middleBand hp hma
        let injT : Fin p → Fin (b - a - 1) := fun i ↦
          if hi : i ∈ excursionSet hk P' g a b then
            ⟨Int.toNat ((P' i).toFun ua - ((k - 1 : ℤ) - b + 1)), by
              obtain ⟨ha_pos, hb_neg, _⟩ := (mem_excursionSet hk P' g a b i).mp hi
              rw [diagPotential] at ha_pos hb_neg
              change 0 < (k - 1 : ℤ) - a - (P' i).toFun ua at ha_pos
              change (k - 1 : ℤ) - b - (P' i).toFun ((revDiagCell hk g b).1.val +
                (revDiagCell hk g b).2.val) < 0 at hb_neg
              rw [← hua_ub] at hb_neg; omega⟩
          else ⟨0, by omega⟩
        have hT_le : (excursionSet hk P' g a b).card ≤ Fintype.card (Fin (b - a - 1)) := by
          refine Finset.card_le_card_of_injOn injT (fun _ _ ↦ Finset.mem_univ _) ?_
          intro i₁ hi₁ i₂ hi₂ heq; by_contra hne
          have hval : (injT i₁).val = (injT i₂).val := congrArg Fin.val heq
          have hi₁m : i₁ ∈ excursionSet hk P' g a b := hi₁
          have hi₂m : i₂ ∈ excursionSet hk P' g a b := hi₂
          simp only [injT, hi₁m, hi₂m, ↓reduceDIte] at hval
          have hb₁ := ((mem_excursionSet hk P' g a b i₁).mp hi₁).2.1
          have hb₂ := ((mem_excursionSet hk P' g a b i₂).mp hi₂).2.1
          rw [diagPotential] at hb₁ hb₂
          change (k - 1 : ℤ) - b - (P' i₁).toFun ((revDiagCell hk g b).1.val +
            (revDiagCell hk g b).2.val) < 0 at hb₁
          change (k - 1 : ℤ) - b - (P' i₂).toFun ((revDiagCell hk g b).1.val +
            (revDiagCell hk g b).2.val) < 0 at hb₂
          rw [← hua_ub] at hb₁ hb₂
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsp := hPspace i₁ i₂ hlt ua hua_le hBa; omega
          · have hsp := hPspace i₂ i₁ hgt ua hua_le hBa; omega
        simp only [Fintype.card_fin] at hT_le; exact hT_le.trans hE_ge
  exact hstrong (b₀ - a₀) a₀ b₀ rfl ha₀ hb₀ hma₀ hmb₀

private lemma revDiagCell_endpoints_mem {k p q : ℕ} (hk : 0 < k) (hq : 0 < q) (hpq : p + q < k)
    (g : DiagWalkSeq k) {t : ℕ} (ht : t = q - 1 ∨ t = 2 * k - 1 - q) :
    revDiagCell hk g t ∈ middleBand k p ∧ revDiagCell hk g t ∈ revMiddleBand k q := by
  have ht_le : t ≤ 2 * k - 2 := by omega
  have hpr := revDiagCell_props hk g ht_le
  have hb := g.abs_le_diagBound t ht_le; rw [diagBound_def, abs_le, min_def] at hb
  rw [mem_middleBand, mem_revMiddleBand]; omega

private lemma cross_contra_helper {k : ℕ} (hk : 0 < k) (f g : DiagWalkSeq k) (a b s : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 * k - 2)
    (hstep : ∀ t < 2 * k - 2,
      |((revDiagCell hk g (t + 1)).1.val : ℤ) + (revDiagCell hk g (t + 1)).2.val -
        (((revDiagCell hk g t).1.val : ℤ) + (revDiagCell hk g t).2.val)| ≤ 1)
    (hstart : ((revDiagCell hk g a).1.val : ℤ) + (revDiagCell hk g a).2.val ≤ s ∧
        s ≤ ((revDiagCell hk g b).1.val : ℤ) + (revDiagCell hk g b).2.val ∨
      ((revDiagCell hk g b).1.val : ℤ) + (revDiagCell hk g b).2.val ≤ s ∧
        s ≤ ((revDiagCell hk g a).1.val : ℤ) + (revDiagCell hk g a).2.val)
    (hcmp : (∀ t, a ≤ t → t ≤ b → diagPotential hk f g t < 0) ∧
        (b : ℤ) = (k - 1 : ℤ) - f.toFun s ∨
      (∀ t, a ≤ t → t ≤ b → 0 < diagPotential hk f g t) ∧
        (a : ℤ) = (k - 1 : ℤ) - f.toFun s) : False := by
  obtain ⟨t, ht1, ht2, htu⟩ := exists_eq_of_abs_step_le_one
    (fun t ↦ ((revDiagCell hk g t).1.val : ℤ) + (revDiagCell hk g t).2.val) a b hab
    (fun t _ ht' ↦ hstep t (by omega)) s hstart
  have htu' : (revDiagCell hk g t).1.val + (revDiagCell hk g t).2.val = s := by omega
  rcases hcmp with ⟨hneg, ht_eq⟩ | ⟨hpos, ht_eq⟩
  · have hpot := hneg t ht1 ht2; rw [diagPotential, htu'] at hpot
    clear hstep hstart hneg htu htu'; omega
  · have hpot := hpos t ht1 ht2; rw [diagPotential, htu'] at hpot
    clear hstep hstart hpos htu htu'; omega

private lemma diagBound_eq_self_of_le {k s : ℕ} (hs : s < k) : diagBound k s = (s : ℤ) := by
  rw [diagBound_def, min_def]; split_ifs <;> omega

private lemma diagBound_eq_symm_of_le {k s : ℕ} (hs : s < k) :
    diagBound k (2 * k - 1 - s - 1) = (s : ℤ) := by
  rw [diagBound_def, min_def]; split_ifs <;> omega

private lemma diagPotential_cross_symm {k p q : ℕ} (hk : 0 < k) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q < k) (f g : DiagWalkSeq k)
    (hno : ∀ rc ∈ middleBand k p ∩ revMiddleBand k q, rc ∈ diagSupport k f →
      rc ∉ revDiagSupport k g)
    (hnotP : ¬ (0 < diagPotential hk f g (q - 1) ∧ diagPotential hk f g (2 * k - 1 - q) < 0)) :
    0 < diagPotential hk g f (p - 1) ∧ diagPotential hk g f (2 * k - 1 - p) < 0 := by
  have hqa := revDiagCell_endpoints_mem hk hq hpq g (t := q - 1) (Or.inl rfl)
  have hqb := revDiagCell_endpoints_mem hk hq hpq g (t := 2 * k - 1 - q) (Or.inr rfl)
  have hpa := revDiagCell_endpoints_mem hk hp (by omega : q + p < k) f (t := p - 1) (Or.inl rfl)
  have hpb := revDiagCell_endpoints_mem hk hp (by omega : q + p < k) f
    (t := 2 * k - 1 - p) (Or.inr rfl)
  have hne_qa : diagPotential hk f g (q - 1) ≠ 0 := fun h0 ↦ hno _ (Finset.mem_inter.mpr hqa)
    ((diagPotential_eq_zero_iff hk f g (by omega)).mp h0)
    (revDiagCell_props hk g (by omega : q - 1 ≤ 2 * k - 2)).1
  have hne_qb : diagPotential hk f g (2 * k - 1 - q) ≠ 0 := fun h0 ↦
    hno _ (Finset.mem_inter.mpr hqb) ((diagPotential_eq_zero_iff hk f g (by omega)).mp h0)
      (revDiagCell_props hk g (by omega : 2 * k - 1 - q ≤ 2 * k - 2)).1
  have hrev_mem : ∀ {s} (hs : s ≤ 2 * k - 2), revDiagCell hk f s ∈ middleBand k q →
      revDiagCell hk f s ∈ revMiddleBand k p → diagPotential hk g f s ≠ 0 :=
    fun {s} hs hmq hmp h0 ↦ by
      have h1 := (diagPotential_eq_zero_iff hk g f hs).mp h0
      have h2 := (revDiagCell_props hk f hs).1
      rw [mem_revMiddleBand] at hmp; rw [mem_middleBand] at hmq
      rw [mem_revDiagSupport] at h2; rw [mem_diagSupport] at h1
      refine hno (rectGridRowRevIso k k (revDiagCell hk f s)) ?_ ?_ ?_
      · rw [Finset.mem_inter, mem_middleBand, mem_revMiddleBand]
        simpa [rectGridRowRevIso_apply, Fin.rev_rev] using And.intro hmp hmq
      · rw [mem_diagSupport]; simpa [rectGridRowRevIso_apply, Fin.rev_rev] using h2
      · rw [mem_revDiagSupport]; simpa [rectGridRowRevIso_apply, Fin.rev_rev] using h1
  have hne_pa := hrev_mem (by omega) hpa.1 hpa.2; have hne_pb := hrev_mem (by omega) hpb.1 hpb.2
  have hanti_q := diagPotential_antitone hk f g (a := q - 1) (b := 2 * k - 1 - q)
    (by omega) (by omega)
  have hug_step : ∀ t < 2 * k - 2,
      |((revDiagCell hk g (t + 1)).1.val : ℤ) + (revDiagCell hk g (t + 1)).2.val -
        (((revDiagCell hk g t).1.val : ℤ) + (revDiagCell hk g t).2.val)| ≤ 1 := fun t ht ↦ by
    have p1 := (revDiagCell_props hk g (by omega : t ≤ 2 * k - 2)).2.2.2
    have p2 := (revDiagCell_props hk g (by omega : t + 1 ≤ 2 * k - 2)).2.2.2
    have hd := g.stepParity.2 t ht; rw [abs_eq zero_le_one] at hd; rw [abs_le]; omega
  have hf1 : |f.toFun (p - 1)| ≤ ((p - 1 : ℕ) : ℤ) := by
    have h := f.abs_le_diagBound (p - 1) (by omega); rwa [diagBound_eq_self_of_le (by omega)] at h
  have hf2 : |f.toFun (2 * k - 1 - p)| ≤ ((p - 1 : ℕ) : ℤ) := by
    have h := f.abs_le_diagBound (2 * k - 1 - p) (by omega)
    rw [show 2 * k - 1 - p = 2 * k - 1 - (p - 1) - 1 by omega] at h ⊢
    rwa [diagBound_eq_symm_of_le (by omega)] at h
  rw [abs_le] at hf1 hf2
  set t₀ := Int.toNat ((k - 1 : ℤ) - f.toFun (p - 1))
  set t₁ := Int.toNat ((k - 1 : ℤ) - f.toFun (2 * k - 1 - p))
  have ht₀_val : (t₀ : ℤ) = (k - 1 : ℤ) - f.toFun (p - 1) := by clear hqa hqb hpa hpb hf2; omega
  have ht₁_val : (t₁ : ℤ) = (k - 1 : ℤ) - f.toFun (2 * k - 1 - p) := by
    clear hqa hqb hpa hpb hf1; omega
  have ht₀_bd : q - 1 ≤ t₀ ∧ t₀ ≤ 2 * k - 1 - q := by clear hqa hqb hpa hpb hf2; omega
  have ht₁_bd : q - 1 ≤ t₁ ∧ t₁ ≤ 2 * k - 1 - q := by clear hqa hqb hpa hpb hf1; omega
  have hpot_pa : diagPotential hk g f (p - 1) =
      ((revDiagCell hk g t₀).1.val : ℤ) + (revDiagCell hk g t₀).2.val - (p - 1 : ℤ) := by
    have hpa_val := (revDiagCell_props hk f (by omega : p - 1 ≤ 2 * k - 2)).2.2.2
    have hg₀ := (revDiagCell_props hk g (by omega : t₀ ≤ 2 * k - 2)).2.2.2
    have hidx : (revDiagCell hk f (p - 1)).1.val + (revDiagCell hk f (p - 1)).2.val = t₀ := by
      clear hqa hqb hpa hpb hf2 hg₀; omega
    rw [diagPotential, hidx]; clear hqa hqb hpa hpb hf1 hf2; omega
  have hpot_pb : diagPotential hk g f (2 * k - 1 - p) =
      ((revDiagCell hk g t₁).1.val : ℤ) + (revDiagCell hk g t₁).2.val - (2 * k - 1 - p : ℕ) := by
    have hpb_val := (revDiagCell_props hk f (by omega : 2 * k - 1 - p ≤ 2 * k - 2)).2.2.2
    have hg₁ := (revDiagCell_props hk g (by omega : t₁ ≤ 2 * k - 2)).2.2.2
    have hidx : (revDiagCell hk f (2 * k - 1 - p)).1.val +
        (revDiagCell hk f (2 * k - 1 - p)).2.val = t₁ := by
      clear hqa hqb hpa hpb hf1 hg₁; omega
    rw [diagPotential, hidx]; clear hqa hqb hpa hpb hf1 hf2; omega
  have hua_bd : ((p - 1 : ℕ) : ℤ) ≤ ((revDiagCell hk g (q - 1)).1.val : ℤ) +
      (revDiagCell hk g (q - 1)).2.val ∧ ((revDiagCell hk g (q - 1)).1.val : ℤ) +
      (revDiagCell hk g (q - 1)).2.val ≤ (2 * k - 1 - p : ℕ) := by
    have hm := hqa.1; rw [mem_middleBand] at hm; clear hqb hpa hpb hne_qa hne_qb; omega
  have hub_bd : ((p - 1 : ℕ) : ℤ) ≤ ((revDiagCell hk g (2 * k - 1 - q)).1.val : ℤ) +
      (revDiagCell hk g (2 * k - 1 - q)).2.val ∧ ((revDiagCell hk g (2 * k - 1 - q)).1.val : ℤ) +
      (revDiagCell hk g (2 * k - 1 - q)).2.val ≤ (2 * k - 1 - p : ℕ) := by
    have hm := hqb.1; rw [mem_middleBand] at hm; clear hqa hpa hpb hne_qa hne_qb; omega
  have hcase : diagPotential hk f g (q - 1) < 0 ∨ 0 < diagPotential hk f g (2 * k - 1 - q) := by
    clear hqa hqb hpa hpb hug_step hf1 hf2 ht₀_val ht₁_val hpot_pa hpot_pb hua_bd hub_bd; omega
  rcases hcase with hq_neg | hq_pos
  · refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
    · have hlt : ((revDiagCell hk g t₀).1.val : ℤ) + (revDiagCell hk g t₀).2.val ≤
          ((p - 1 : ℕ) : ℤ) := by
        clear hug_step hf1 hf2 ht₀_val ht₁_val hpot_pb hua_bd hub_bd hq_neg; omega
      exact cross_contra_helper hk f g (q - 1) t₀ (p - 1) ht₀_bd.1 (by omega) hug_step
        (Or.inr ⟨hlt, hua_bd.1⟩) (Or.inl ⟨fun t ht1 _ ↦
          (diagPotential_antitone hk f g ht1 (by omega)).trans_lt hq_neg, ht₀_val⟩)
    · have hgt : (2 * k - 1 - p : ℕ) ≤
          ((revDiagCell hk g t₁).1.val : ℤ) + (revDiagCell hk g t₁).2.val := by
        clear hug_step hf1 hf2 ht₀_val ht₁_val hpot_pa hua_bd hub_bd hq_neg; omega
      exact cross_contra_helper hk f g (q - 1) t₁ (2 * k - 1 - p) ht₁_bd.1 (by omega) hug_step
        (Or.inl ⟨hua_bd.2, hgt⟩) (Or.inl ⟨fun t ht1 _ ↦
          (diagPotential_antitone hk f g ht1 (by omega)).trans_lt hq_neg, ht₁_val⟩)
  · refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
    · have hlt : ((revDiagCell hk g t₀).1.val : ℤ) + (revDiagCell hk g t₀).2.val ≤
          ((p - 1 : ℕ) : ℤ) := by
        clear hug_step hf1 hf2 ht₀_val ht₁_val hpot_pb hua_bd hub_bd hq_pos; omega
      exact cross_contra_helper hk f g t₀ (2 * k - 1 - q) (p - 1) ht₀_bd.2 (by omega) hug_step
        (Or.inl ⟨hlt, hub_bd.1⟩) (Or.inr ⟨fun t _ ht2 ↦
          lt_of_lt_of_le hq_pos (diagPotential_antitone hk f g ht2 (by omega)), ht₀_val⟩)
    · have hgt : (2 * k - 1 - p : ℕ) ≤
          ((revDiagCell hk g t₁).1.val : ℤ) + (revDiagCell hk g t₁).2.val := by
        clear hug_step hf1 hf2 ht₀_val ht₁_val hpot_pa hua_bd hub_bd hq_pos; omega
      exact cross_contra_helper hk f g t₁ (2 * k - 1 - q) (2 * k - 1 - p) ht₁_bd.2 (by omega)
        hug_step (Or.inr ⟨hub_bd.2, hgt⟩) (Or.inr ⟨fun t _ ht2 ↦
          lt_of_lt_of_le hq_pos (diagPotential_antitone hk f g ht2 (by omega)), ht₁_val⟩)

private lemma revDiagSupport_disjoint_on_revMiddleBand {k q : ℕ} (Q' : Fin q → DiagWalkSeq k)
    (hQspace : ∀ i j : Fin q, i < j → ∀ u ≤ 2 * k - 2, (q : ℤ) - 1 ≤ diagBound k u →
      (Q' i).toFun u + 2 ≤ (Q' j).toFun u) {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) {rc : Fin k × Fin k}
    (hm : rc ∈ revMiddleBand k q) (h1 : rc ∈ revDiagSupport k (Q' j₁)) :
    rc ∉ revDiagSupport k (Q' j₂) := by
  intro h2; rw [mem_revMiddleBand] at hm; rw [mem_revDiagSupport] at h1 h2
  have ha := (Fin.rev rc.1).isLt; have hb := rc.2.isLt
  have hB : (q : ℤ) - 1 ≤ diagBound k ((Fin.rev rc.1).val + rc.2.val) := by
    rw [diagBound_def, le_min_iff]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsp := hQspace _ _ hlt _ (by omega) hB; omega
  · have hsp := hQspace _ _ hgt _ (by omega) hB; omega

private lemma diagSupport_disjoint_on_middleBand {k p : ℕ} (hp : 0 < p) (P' : Fin p → DiagWalkSeq k)
    (hPspace : ∀ i j : Fin p, i < j → ∀ u ≤ 2 * k - 2, (p : ℤ) - 1 ≤ diagBound k u →
      (P' i).toFun u + 2 ≤ (P' j).toFun u) {i₁ i₂ : Fin p} (hne : i₁ ≠ i₂) {rc : Fin k × Fin k}
    (hm : rc ∈ middleBand k p) (h1 : rc ∈ diagSupport k (P' i₁)) :
    rc ∉ diagSupport k (P' i₂) := by
  intro h2; have hB := diagBound_ge_of_mem_middleBand hp hm; rw [mem_diagSupport] at h1 h2
  have ha := rc.1.isLt; have hb := rc.2.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsp := hPspace _ _ hlt _ (by omega) hB; omega
  · have hsp := hPspace _ _ hgt _ (by omega) hB; omega

private lemma card_inter_diagSupport_ge {k p q : ℕ} (hk : 0 < k) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q < k) (P' : Fin p → DiagWalkSeq k) (Q' : Fin q → DiagWalkSeq k)
    (hPspace : ∀ i j : Fin p, i < j → ∀ u ≤ 2 * k - 2, (p : ℤ) - 1 ≤ diagBound k u →
      (P' i).toFun u + 2 ≤ (P' j).toFun u)
    (hQspace : ∀ i j : Fin q, i < j → ∀ u ≤ 2 * k - 2, (q : ℤ) - 1 ≤ diagBound k u →
      (Q' i).toFun u + 2 ≤ (Q' j).toFun u)
    (hPcov : ∀ rc : Fin k × Fin k, rc ∉ middleBand k p → ∃ i : Fin p, rc ∈ diagSupport k (P' i))
    (hQcov : ∀ rc : Fin k × Fin k, rc ∉ revMiddleBand k q →
      ∃ j : Fin q, rc ∈ revDiagSupport k (Q' j)) :
    p * q ≤ ((Finset.univ.biUnion fun i ↦ diagSupport k (P' i)) ∩
      (Finset.univ.biUnion fun j ↦ revDiagSupport k (Q' j))).card := by
  let UP := Finset.univ.biUnion fun i ↦ diagSupport k (P' i)
  let UQ := Finset.univ.biUnion fun j ↦ revDiagSupport k (Q' j)
  let IM := (Finset.univ : Finset (Fin p × Fin q)).filter fun ij ↦
    (diagSupport k (P' ij.1) ∩ revDiagSupport k (Q' ij.2) ∩
      middleBand k p ∩ revMiddleBand k q).Nonempty
  let IP := (Finset.univ : Finset (Fin p × Fin q)).filter fun ij ↦
    ij ∉ IM ∧ ij.1 ∈ excursionSet hk P' (Q' ij.2) (q - 1) (2 * k - 1 - q)
  let IQ := (Finset.univ : Finset (Fin p × Fin q)).filter fun ij ↦
    ij ∉ IM ∧ ij.2 ∈ excursionSet hk Q' (P' ij.1) (p - 1) (2 * k - 1 - p)
  have huniv : (Finset.univ : Finset (Fin p × Fin q)) ⊆ IM ∪ IP ∪ IQ := fun ⟨i, j⟩ _ ↦ by
    by_cases him : (i, j) ∈ IM
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ him)
    by_cases hip : i ∈ excursionSet hk P' (Q' j) (q - 1) (2 * k - 1 - q)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him, hip⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him, ?_⟩)
    have hno : ∀ rc ∈ middleBand k p ∩ revMiddleBand k q, rc ∈ diagSupport k (P' i) →
        rc ∉ revDiagSupport k (Q' j) := fun rc hrc hp1 hq1 ↦ him (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rc, by
        simp only [Finset.mem_inter] at hrc ⊢; exact ⟨⟨⟨hp1, hq1⟩, hrc.1⟩, hrc.2⟩⟩)
    have hnotP : ¬ (0 < diagPotential hk (P' i) (Q' j) (q - 1) ∧
        diagPotential hk (P' i) (Q' j) (2 * k - 1 - q) < 0) := by
      rintro ⟨h1, h2⟩; apply hip; rw [mem_excursionSet]
      refine ⟨h1, h2, fun t ht1 ht2 hmp h0 ↦ ?_⟩
      have hrev := revDiagCell_props hk (Q' j) (by omega : t ≤ 2 * k - 2)
      exact hno _ (Finset.mem_inter.mpr ⟨hmp, by rw [mem_revMiddleBand, hrev.2.1]; omega⟩)
        ((diagPotential_eq_zero_iff hk (P' i) (Q' j) (by omega)).mp h0) hrev.1
    obtain ⟨hpa, hpb⟩ := diagPotential_cross_symm hk hp hq hpq (P' i) (Q' j) hno hnotP
    rw [mem_excursionSet]; refine ⟨hpa, hpb, fun s hs1 hs2 hmq h0 ↦ ?_⟩
    have hrev := revDiagCell_props hk (P' i) (by omega : s ≤ 2 * k - 2)
    refine hno (rectGridRowRevIso k k (revDiagCell hk (P' i) s)) ?_ ?_ ?_
    · rw [Finset.mem_inter, mem_middleBand, mem_revMiddleBand]; rw [mem_middleBand] at hmq
      have hpr := hrev.2.1
      simp only [rectGridRowRevIso_apply, Fin.rev_rev, Fin.val_rev] at hpr ⊢
      exact ⟨⟨by omega, by omega⟩, hmq⟩
    · have hmem := hrev.1; rw [mem_revDiagSupport] at hmem; rw [mem_diagSupport]
      simpa [rectGridRowRevIso_apply, Fin.rev_rev] using hmem
    · have hmem := (diagPotential_eq_zero_iff hk (Q' j) (P' i) (by omega)).mp h0
      rw [mem_diagSupport] at hmem; rw [mem_revDiagSupport]
      simpa [rectGridRowRevIso_apply, Fin.rev_rev] using hmem
  have hIM_le : IM.card ≤ (UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q).card := by
    have hch : ∀ ij : Fin p × Fin q, ij ∈ IM →
        ∃ rc ∈ UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q,
          rc ∈ diagSupport k (P' ij.1) ∧ rc ∈ revDiagSupport k (Q' ij.2) := by
      intro ij hij; obtain ⟨rc, hrc⟩ := (Finset.mem_filter.mp hij).2
      simp only [Finset.mem_inter] at hrc; refine ⟨rc, ?_, hrc.1.1.1, hrc.1.1.2⟩
      simp only [UP, UQ, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨⟨⟨⟨ij.1, hrc.1.1.1⟩, ⟨ij.2, hrc.1.1.2⟩⟩, hrc.1.2⟩, hrc.2⟩
    choose w hw_mem hw_pq using hch
    refine Finset.card_le_card_of_injOn
      (fun ij ↦ if h : ij ∈ IM then w ij h else (⟨0, hk⟩, ⟨0, hk⟩))
      (fun ij hij ↦ by
        have hij' : ij ∈ IM := hij
        simp only [hij', ↓reduceDIte]
        exact hw_mem ij hij')
      fun ij₁ hij₁ ij₂ hij₂ heq ↦ ?_
    have h₁ : ij₁ ∈ IM := hij₁; have h₂ : ij₂ ∈ IM := hij₂; simp only [h₁, h₂, ↓reduceDIte] at heq
    have hrc₁ := hw_mem ij₁ h₁; simp only [Finset.mem_inter] at hrc₁
    exact Prod.ext (by_contra fun hne ↦ diagSupport_disjoint_on_middleBand hp P' hPspace hne
      hrc₁.1.2 (hw_pq ij₁ h₁).1 (heq ▸ (hw_pq ij₂ h₂).1)) (by_contra fun hne ↦
        revDiagSupport_disjoint_on_revMiddleBand Q' hQspace hne hrc₁.2
          (hw_pq ij₁ h₁).2 (heq ▸ (hw_pq ij₂ h₂).2))
  have hIP_le : IP.card ≤ (UQ \ middleBand k p).card := by
    have hsub : IP ⊆ Finset.univ.biUnion fun j : Fin q ↦
        (excursionSet hk P' (Q' j) (q - 1) (2 * k - 1 - q)).map
          ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := fun ⟨i, j⟩ hij ↦ by
      simp only [IP, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_map.mpr ⟨i, hij.2, rfl⟩⟩
    have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
        (fun j ↦ revDiagSupport k (Q' j) \ middleBand k p) := fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_left.mpr fun rc hr₁ hr₂ ↦ revDiagSupport_disjoint_on_revMiddleBand Q' hQspace
        hne (compl_middleBand_subset_revMiddleBand hpq (Finset.mem_sdiff.mp hr₁).2)
        (Finset.mem_sdiff.mp hr₁).1 (Finset.mem_sdiff.mp hr₂).1
    have huq : UQ \ middleBand k p =
        Finset.univ.biUnion fun j : Fin q ↦ revDiagSupport k (Q' j) \ middleBand k p := by
      ext rc; simp [UQ]
    rw [huq, Finset.card_biUnion hdisj]
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Finset.card_map]
    have ha := (revDiagCell_endpoints_mem hk hq hpq (Q' j) (t := q - 1) (Or.inl rfl)).1
    have hb := (revDiagCell_endpoints_mem hk hq hpq (Q' j) (t := 2 * k - 1 - q) (Or.inr rfl)).1
    refine (excursion_card_le hk hp (by omega) P' hPspace (Q' j) (q - 1) (2 * k - 1 - q)
      (by omega) (by omega) ha hb).trans (Finset.card_le_card_of_injOn
        (fun t ↦ revDiagCell hk (Q' j) t)
        (fun t ht ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
          exact Finset.mem_sdiff.mpr ⟨(revDiagCell_props hk (Q' j) (by omega)).1, ht.2⟩)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
          have p1 := (revDiagCell_props hk (Q' j) (by omega : t₁ ≤ 2 * k - 2)).2.1
          have p2 := (revDiagCell_props hk (Q' j) (by omega : t₂ ≤ 2 * k - 2)).2.1
          dsimp only at heq; rw [← p1, ← p2, heq]))
  have hIQ_le : IQ.card ≤ (UP \ revMiddleBand k q).card := by
    have hsub : IQ ⊆ Finset.univ.biUnion fun i : Fin p ↦
        (excursionSet hk Q' (P' i) (p - 1) (2 * k - 1 - p)).map
          ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := fun ⟨i, j⟩ hij ↦ by
      simp only [IQ, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_map.mpr ⟨j, hij.2, rfl⟩⟩
    have hdisj : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
        (fun i ↦ diagSupport k (P' i) \ revMiddleBand k q) := fun i₁ _ i₂ _ hne ↦
      Finset.disjoint_left.mpr fun rc hr₁ hr₂ ↦ diagSupport_disjoint_on_middleBand hp P' hPspace
        hne (compl_revMiddleBand_subset_middleBand hpq (Finset.mem_sdiff.mp hr₁).2)
        (Finset.mem_sdiff.mp hr₁).1 (Finset.mem_sdiff.mp hr₂).1
    have hup : UP \ revMiddleBand k q =
        Finset.univ.biUnion fun i : Fin p ↦ diagSupport k (P' i) \ revMiddleBand k q := by
      ext rc; simp [UP]
    rw [hup, Finset.card_biUnion hdisj]
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.card_map]
    have ha := (revDiagCell_endpoints_mem hk hp (by omega : q + p < k) (P' i)
      (t := p - 1) (Or.inl rfl)).1
    have hb := (revDiagCell_endpoints_mem hk hp (by omega : q + p < k) (P' i)
      (t := 2 * k - 1 - p) (Or.inr rfl)).1
    refine (excursion_card_le hk hq (by omega) Q' hQspace (P' i) (p - 1) (2 * k - 1 - p)
      (by omega) (by omega) ha hb).trans (Finset.card_le_card_of_injOn
        (fun s ↦ rectGridRowRevIso k k (revDiagCell hk (P' i) s))
        (fun s hs ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hs
          have h1 := (revDiagCell_props hk (P' i) (by omega : s ≤ 2 * k - 2)).1
          rw [mem_revDiagSupport] at h1
          refine Finset.mem_sdiff.mpr ⟨(mem_diagSupport _ _).mpr ?_, fun hm ↦ hs.2 ?_⟩
          · simpa [rectGridRowRevIso_apply, Fin.rev_rev] using h1
          · rw [mem_revMiddleBand] at hm; rw [mem_middleBand]
            simpa [rectGridRowRevIso_apply, Fin.rev_rev] using hm)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hs₁ hs₂
          dsimp only at heq
          have heq' := (rectGridRowRevIso k k).injective heq
          have p1 := (revDiagCell_props hk (P' i) (by omega : s₁ ≤ 2 * k - 2)).2.1
          have p2 := (revDiagCell_props hk (P' i) (by omega : s₂ ≤ 2 * k - 2)).2.1
          rw [← p1, ← p2, heq']))
  have hsub_all : (UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q) ∪
      (UQ \ middleBand k p) ∪ (UP \ revMiddleBand k q) ⊆ UP ∩ UQ := fun rc hrc ↦ by
    rcases Finset.mem_union.mp hrc with h1 | h3
    · rcases Finset.mem_union.mp h1 with h1a | h2
      · simp only [Finset.mem_inter] at h1a; exact Finset.mem_inter.mpr ⟨h1a.1.1.1, h1a.1.1.2⟩
      · rw [Finset.mem_sdiff] at h2; obtain ⟨i, hi⟩ := hPcov rc h2.2
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩, h2.1⟩
    · rw [Finset.mem_sdiff] at h3; obtain ⟨j, hj⟩ := hQcov rc h3.2
      exact Finset.mem_inter.mpr ⟨h3.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩⟩
  have hd12 : Disjoint (UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q) (UQ \ middleBand k p) :=
    Finset.disjoint_left.mpr fun rc h1 h2 ↦ (Finset.mem_sdiff.mp h2).2
      (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
  have hd13 : Disjoint ((UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q) ∪ (UQ \ middleBand k p))
      (UP \ revMiddleBand k q) := Finset.disjoint_left.mpr fun rc h1 h2 ↦ by
    rw [Finset.mem_sdiff] at h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact h2.2 (Finset.mem_inter.mp h1a).2
    · exact h2.2 (compl_middleBand_subset_revMiddleBand hpq (Finset.mem_sdiff.mp h1b).2)
  calc p * q = (Finset.univ : Finset (Fin p × Fin q)).card := by simp
    _ ≤ (IM ∪ IP ∪ IQ).card := Finset.card_le_card huniv
    _ ≤ IM.card + IP.card + IQ.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q).card +
          (UQ \ middleBand k p).card + (UP \ revMiddleBand k q).card := by omega
    _ = ((UP ∩ UQ ∩ middleBand k p ∩ revMiddleBand k q) ∪
          (UQ \ middleBand k p) ∪ (UP \ revMiddleBand k q)).card := by
        rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd13]
    _ ≤ (UP ∩ UQ).card := Finset.card_le_card hsub_all

end ExcursionIntersection

section FisherFitzpatrickMain

/-- **Fisher--Fitzpatrick Monotone Walk Union Bound**: for `0 < k` and `p + q < k`, the union of
the vertex supports of `p` $(+, +)$-monotone walks and `q` $(+, -)$-monotone walks in
`Combinatorics.Grid.rectGridGraph` $k$ $k$ has cardinality at most
`2 * k * (p + q) - (p ^ 2 + p * q + q ^ 2)`. -/
theorem card_union_monotonePP_monotonePM_le {k p q : ℕ} (hk : 0 < k) (hpq : p + q < k)
    (P : Fin p → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v)
    (hP : ∀ i, IsMonotonePPWalk (P i).2.2)
    (Q : Fin q → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v)
    (hQ : ∀ j, IsMonotonePMWalk (Q j).2.2) :
    ((Finset.univ.biUnion fun i ↦ (P i).2.2.support.toFinset) ∪
      (Finset.univ.biUnion fun j ↦ (Q j).2.2.support.toFinset)).card ≤
      2 * k * (p + q) - (p ^ 2 + p * q + q ^ 2) := by
  let Qrev : Fin q → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v :=
    fun j ↦ ⟨_, _, (Q j).2.2.map (rectGridRowRevIso k k).toHom⟩
  have hQrev : ∀ j, IsMonotonePPWalk (Qrev j).2.2 :=
    fun j ↦ (isMonotonePPWalk_map_rowRev_iff (Q j).2.2).mpr (hQ j)
  obtain ⟨P', hPsub, _, hPspace, hPcov⟩ := expandPPFamily hk P hP
  obtain ⟨Q', hQsub, _, hQspace, hQcov⟩ := expandPPFamily hk Qrev hQrev
  let UP := Finset.univ.biUnion fun i ↦ diagSupport k (P' i)
  let UQ := Finset.univ.biUnion fun j ↦ revDiagSupport k (Q' j)
  have hQsub' : (Finset.univ.biUnion fun j ↦ (Q j).2.2.support.toFinset) ⊆ UQ := by
    intro rc hrc; rw [Finset.mem_biUnion] at hrc; obtain ⟨j, _, hj⟩ := hrc
    have hjrev : rectGridRowRevIso k k rc ∈
        Finset.univ.biUnion fun j ↦ (Qrev j).2.2.support.toFinset := by
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
      rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map]
      exact ⟨rc, List.mem_toFinset.mp hj, rfl⟩
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp (hQsub hjrev)
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, ?_⟩
    rw [mem_revDiagSupport]; rw [mem_diagSupport] at hm; simpa [rectGridRowRevIso_apply] using hm
  have hUP_le : UP.card ≤ 2 * k * p - p ^ 2 :=
    card_biUnion_diagSupport_le (by omega) P' hPspace
  have hUQ_le : UQ.card ≤ 2 * k * q - q ^ 2 := by
    let UQ0 := Finset.univ.biUnion fun j ↦ diagSupport k (Q' j)
    have hcard : UQ.card = UQ0.card := by
      have himg : UQ = UQ0.map (rectGridRowRevIso k k).toEquiv.toEmbedding := by
        ext rc; simp only [UQ, UQ0, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
          Finset.mem_biUnion, Finset.mem_univ, true_and, mem_revDiagSupport, mem_diagSupport]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨rectGridRowRevIso k k rc, ⟨j, by
          simpa [rectGridRowRevIso_apply] using hj⟩, by ext <;> simp⟩,
          fun ⟨_, ⟨j, hj⟩, h⟩ ↦ ⟨j, by rw [← h]; simpa [rectGridRowRevIso_apply] using hj⟩⟩
      rw [himg, Finset.card_map]
    rw [hcard]; exact card_biUnion_diagSupport_le (by omega) Q' hQspace
  have hinter : p * q ≤ (UP ∩ UQ).card := by
    by_cases hp0 : p = 0
    · subst hp0; simp
    by_cases hq0 : q = 0
    · subst hq0; simp
    refine card_inter_diagSupport_ge hk (Nat.pos_of_ne_zero hp0) (Nat.pos_of_ne_zero hq0) hpq
      P' Q' hPspace hQspace (fun rc hrc ↦ hPcov rc hrc (Nat.pos_of_ne_zero hp0))
      (fun rc hrc ↦ ?_)
    have hrc' : rectGridRowRevIso k k rc ∉ middleBand k q := fun hm ↦ hrc (by
      rw [mem_revMiddleBand]; rw [mem_middleBand] at hm; simpa [rectGridRowRevIso_apply] using hm)
    obtain ⟨j, hj⟩ := hQcov (rectGridRowRevIso k k rc) hrc' (Nat.pos_of_ne_zero hq0)
    exact ⟨j, by rw [mem_revDiagSupport]; rw [mem_diagSupport] at hj
                 simpa [rectGridRowRevIso_apply] using hj⟩
  have hcard_union := Finset.card_union_add_card_inter UP UQ
  have h1 : p ^ 2 ≤ 2 * k * p := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  have h2 : q ^ 2 ≤ 2 * k * q := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
  have h3 : p ^ 2 + p * q + q ^ 2 ≤ 2 * k * (p + q) := by
    have hpq1 : p ^ 2 ≤ k * p := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
    have hpq2 : q ^ 2 ≤ k * q := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
    have hpq3 : p * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
    have hlin : k * p + k * q + k * q ≤ 2 * k * (p + q) := by nlinarith
    omega
  have hle_total : (UP ∪ UQ).card ≤ 2 * k * (p + q) - (p ^ 2 + p * q + q ^ 2) := by
    zify at hcard_union; zify [h1, h2, h3] at hUP_le hUQ_le ⊢
    have hlin : 2 * (k : ℤ) * ((p : ℤ) + q) = 2 * k * p + 2 * k * q := by ring
    linarith
  exact (Finset.card_le_card (Finset.union_subset_union hPsub hQsub')).trans hle_total

/-- **Fisher--Fitzpatrick Lower Bound**: every isometric path cover of the square grid
$\Gamma_{k, k}$ requires at least $(2k + 2) / 3 = \lceil 2k / 3 \rceil$ geodesics. -/
theorem le_isometricPathNum_rectGridGraph_square (k : ℕ) :
    (2 * k + 2) / 3 ≤ (rectGridGraph k k).isometricPathNum := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨ℱ, hcard, hcov⟩ := (rectGridGraph k k).exists_finset_card_eq_isometricPathNum
  rw [← hcard]
  by_contra! hlt
  have hlt_k : ℱ.card < k := lt_of_lt_of_le hlt (by omega)
  let ℱP := ℱ.filter fun w ↦ IsMonotonePPWalk w.2.2 ∨ IsMonotonePPWalk w.2.2.reverse
  let ℱQ := ℱ \ ℱP
  have hpq_eq : ℱP.card + ℱQ.card = ℱ.card :=
    (Nat.add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _))
  have wP : ∀ w ∈ ℱP, ∃ p : Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v,
      IsMonotonePPWalk p.2.2 ∧ p.2.2.support.toFinset = w.2.2.support.toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with h | h
    · exact ⟨w, h, rfl⟩
    · exact ⟨⟨w.2.1, w.1, w.2.2.reverse⟩, h, by simp⟩
  have wQ : ∀ w ∈ ℱQ, ∃ q : Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v,
      IsMonotonePMWalk q.2.2 ∧ q.2.2.support.toFinset = w.2.2.support.toFinset := by
    intro w hw
    have hw' := Finset.mem_sdiff.mp hw
    have hnotP : ¬ (IsMonotonePPWalk w.2.2 ∨ IsMonotonePPWalk w.2.2.reverse) :=
      fun h ↦ hw'.2 (Finset.mem_filter.mpr ⟨hw'.1, h⟩)
    rcases isMonotonePP_or_PM_of_isGeodesic (hcov.1 _ hw'.1) with h1 | h2 | h3 | h4
    · exact (hnotP (Or.inl h1)).elim
    · exact (hnotP (Or.inr h2)).elim
    · exact ⟨w, h3, rfl⟩
    · exact ⟨⟨w.2.1, w.1, w.2.2.reverse⟩, h4, by simp⟩
  choose fP hfP_mono hfP_supp using wP
  choose fQ hfQ_mono hfQ_supp using wQ
  let eP : Fin ℱP.card ≃ ℱP := ℱP.equivFin.symm
  let eQ : Fin ℱQ.card ≃ ℱQ := ℱQ.equivFin.symm
  let P : Fin ℱP.card → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v :=
    fun i ↦ fP (eP i).1 (eP i).2
  let Q : Fin ℱQ.card → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v :=
    fun j ↦ fQ (eQ j).1 (eQ j).2
  have huniv : (Finset.univ : Finset (Fin k × Fin k)) ⊆
      (Finset.univ.biUnion fun i ↦ (P i).2.2.support.toFinset) ∪
        (Finset.univ.biUnion fun j ↦ (Q j).2.2.support.toFinset) := by
    intro rc _
    obtain ⟨w, hwℱ, hwrc⟩ := hcov.2 rc
    by_cases hwP : w ∈ ℱP
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨eP.symm ⟨w, hwP⟩,
        Finset.mem_univ _, ?_⟩)
      dsimp only [P]; rw [Equiv.apply_symm_apply]; simp [hfP_supp, hwrc]
    · have hwQ : w ∈ ℱQ := Finset.mem_sdiff.mpr ⟨hwℱ, hwP⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨eQ.symm ⟨w, hwQ⟩,
        Finset.mem_univ _, ?_⟩)
      dsimp only [Q]; rw [Equiv.apply_symm_apply]; simp [hfQ_supp, hwrc]
  have hcard_u := (Finset.card_le_card huniv).trans
    (card_union_monotonePP_monotonePM_le hk (hpq_eq.symm ▸ hlt_k) P
      (fun i ↦ hfP_mono _ _) Q (fun j ↦ hfQ_mono _ _))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two] at hcard_u
  have h3S : 3 * (ℱP.card + ℱQ.card) < 2 * k := by omega
  have hsub_nat : ℱP.card ^ 2 + ℱP.card * ℱQ.card + ℱQ.card ^ 2 ≤
      2 * k * (ℱP.card + ℱQ.card) := by
    have h1 : ℱP.card ^ 2 ≤ k * ℱP.card := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : ℱQ.card ^ 2 ≤ k * ℱQ.card := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : ℱP.card * ℱQ.card ≤ k * ℱQ.card := Nat.mul_le_mul_right _ (by omega)
    have hlin : k * ℱP.card + k * ℱQ.card + k * ℱQ.card ≤
        2 * k * (ℱP.card + ℱQ.card) := by
      calc k * ℱP.card + k * ℱQ.card + k * ℱQ.card
            ≤ 2 * (k * ℱP.card) + 2 * (k * ℱQ.card) := by omega
        _ = 2 * k * (ℱP.card + ℱQ.card) := by ring
    omega
  have hquad : 4 * (k ^ 2 : ℤ) ≤ 4 * ((2 * k * (ℱP.card + ℱQ.card) -
      (ℱP.card ^ 2 + ℱP.card * ℱQ.card + ℱQ.card ^ 2) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left 4 hcard_u
  zify [hsub_nat] at hquad
  have hmul_pos : (0 : ℤ) < (2 * (k : ℤ) - 3 * ((ℱP.card : ℤ) + ℱQ.card)) *
      (2 * k - (ℱP.card + ℱQ.card)) := mul_pos (by omega) (by omega)
  have hsq : (0 : ℤ) ≤ ((ℱP.card : ℤ) - ℱQ.card) ^ 2 := sq_nonneg _
  have hid : (2 * (k : ℤ) - 3 * ((ℱP.card : ℤ) + ℱQ.card)) * (2 * k - (ℱP.card + ℱQ.card)) +
      ((ℱP.card : ℤ) - ℱQ.card) ^ 2 = 4 * (k : ℤ) ^ 2 - 4 * (2 * k * (ℱP.card + ℱQ.card) -
        (ℱP.card ^ 2 + ℱP.card * ℱQ.card + ℱQ.card ^ 2)) := by ring
  linarith

/-- **Fisher--Fitzpatrick Theorem on Square Grids**: for every $k \in \mathbb{N}$,
`(rectGridGraph k k).isometricPathNum = (2 * k + 2) / 3 = ⌈2k / 3⌉`. -/
theorem isometricPathNum_rectGridGraph_square (k : ℕ) :
    (rectGridGraph k k).isometricPathNum = (2 * k + 2) / 3 :=
  le_antisymm (isometricPathNum_rectGridGraph_square_le k)
    (le_isometricPathNum_rectGridGraph_square k)

/-- **Fisher--Fitzpatrick Theorem on Self Box Products of Path Graphs**: for every
$k \in \mathbb{N}$,
`(SimpleGraph.boxProd (SimpleGraph.pathGraph k) (SimpleGraph.pathGraph k)).isometricPathNum`
equals `(2 * k + 2) / 3`. -/
theorem isometricPathNum_boxProd_pathGraph_self (k : ℕ) :
    (SimpleGraph.boxProd (SimpleGraph.pathGraph k)
      (SimpleGraph.pathGraph k)).isometricPathNum =
      (2 * k + 2) / 3 :=
  (rectGridIsoBoxProd k k).isometricPathNum_eq.symm.trans
    (isometricPathNum_rectGridGraph_square k)

/-- **Nontrivial witness (`ip = 3`)**: the $4 \times 4$ square grid graph has isometric path number
`3`. -/
theorem isometricPathNum_rectGridGraph_four : (rectGridGraph 4 4).isometricPathNum = 3 := by
  simp [isometricPathNum_rectGridGraph_square]

/-- **Nontrivial witness (`ip = 4`)**: the $5 \times 5$ square grid graph has isometric path number
`4`. -/
theorem isometricPathNum_rectGridGraph_five : (rectGridGraph 5 5).isometricPathNum = 4 := by
  simp [isometricPathNum_rectGridGraph_square]

end FisherFitzpatrickMain

end Combinatorics.Grid
