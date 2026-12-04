module

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertVariety
public import PaperLib.GroupTheory.Perm.KBruhat

/-!
# Projected Richardson Varieties and Sottile's Pieri Direct-Sum Decomposition

Sottile's ambient coordinate-subspace bound and Pieri direct-sum decomposition for projected
Richardson varieties $Y_w^u \subseteq \mathrm{Gr}_K(m, K^n)$ and
$Z_w^u \subseteq \mathbb{P}(K^n)$ over an arbitrary division ring $K$, bridged to
`Equiv.Perm.KBruhatLE`, `Equiv.Perm.PieriKBruhat`, and `Equiv.Perm.pieriRevSupport`.

## Main declarations

- `Module.CompleteFlag.IsKBruhatStep`, `isKBruhatStep_def`,
  `Module.CompleteFlag.IsKBruhatChain`, `Module.CompleteFlag.IsPieriKBruhatChain`,
  `isPieriKBruhatChain_def`: saturated $m$-Bruhat and Pieri $m$-Bruhat chains.
- `Module.CompleteFlag.kBruhatCover_iff_exists_isKBruhatStep`,
  `Module.CompleteFlag.kBruhatLE_iff_exists_isKBruhatChain`,
  `Module.CompleteFlag.pieriKBruhat_iff_exists_isPieriKBruhatChain`,
  `Module.CompleteFlag.pieriRevSupport_eq_image_rev_apply`: exact bridges to
  `PaperLib.GroupTheory.Perm.KBruhat`.
- `Module.CompleteFlag.subspace_le_span_of_isKBruhatChain`,
  `Module.CompleteFlag.subspace_le_span_of_kBruhatLE`,
  `Module.CompleteFlag.projectedRichardsonProj_subset_span_of_isKBruhatChain`,
  `Module.CompleteFlag.projectedRichardsonProj_subset_span_pieriRevSupport`:
  Sottile's ambient coordinate-subspace bound.
- `Module.CompleteFlag.pieriSupportSet`, `pieriSupportSet_def`,
  `Module.CompleteFlag.pieriSupportSubspace`, `pieriSupportSubspace_def`,
  `Module.CompleteFlag.pieriComplementSet`, `pieriComplementSet_def`,
  `Module.CompleteFlag.pieriComplementSubspace`, `pieriComplementSubspace_def`,
  `Module.CompleteFlag.finrank_pieriSupportSubspace`,
  `Module.CompleteFlag.iSup_pieriSupportSubspace_eq_span`,
  `Module.CompleteFlag.iSup_pieriSupportSubspace_eq_span_pieriRevSupport`,
  `Module.CompleteFlag.iSup_pieriSupportSubspace_sup_complement`,
  `Module.CompleteFlag.disjoint_iSup_pieriSupportSubspace_complement`,
  `Module.CompleteFlag.disjoint_pieriSupportSubspace`,
  `Module.CompleteFlag.finrank_inf_pieriSupportSubspace_eq_one`:
  Sottile's Pieri direct-sum decomposition and intersection theorem.
-/

@[expose] public section

open TauCeti

namespace Module.CompleteFlag

section SottileDecomposition

variable {K : Type*} [DivisionRing K] {n m : ℕ}

/-- A single $m$-Bruhat cover step $w' = w \cdot (a\; b)$ with $a < m \le b$, $w(a) < w(b)$,
and no intermediate value strictly between $w(a)$ and $w(b)$ at positions between $a$ and $b$. -/
def IsKBruhatStep (m : ℕ) (w w' : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a.val < m ∧ m ≤ b.val ∧ w' = w * Equiv.swap a b ∧ w a < w b ∧
    ∀ q : Fin n, a < q → q < b → ¬ (w a < w q ∧ w q < w b)

theorem isKBruhatStep_def (m : ℕ) (w w' : Equiv.Perm (Fin n)) (a b : Fin n) :
    IsKBruhatStep m w w' a b ↔
      a.val < m ∧ m ≤ b.val ∧ w' = w * Equiv.swap a b ∧ w a < w b ∧
        ∀ q : Fin n, a < q → q < b → ¬ (w a < w q ∧ w q < w b) := Iff.rfl

/-- An **$m$-Bruhat chain** from $w$ to $u$ is a finite list of $m$-Bruhat cover steps. -/
inductive IsKBruhatChain (m : ℕ) :
    Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List (Fin n × Fin n) → Prop
  | nil (w : Equiv.Perm (Fin n)) : IsKBruhatChain m w w []
  | cons {w w' u : Equiv.Perm (Fin n)} {a b : Fin n} {rest : List (Fin n × Fin n)}
      (hstep : IsKBruhatStep m w w' a b) (hrest : IsKBruhatChain m w' u rest) :
      IsKBruhatChain m w u ((a, b) :: rest)

@[simp]
theorem isKBruhatChain_nil_iff {w u : Equiv.Perm (Fin n)} :
    IsKBruhatChain m w u [] ↔ w = u :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ IsKBruhatChain.nil w⟩

/-- A **Pieri $m$-Bruhat chain** is an $m$-Bruhat chain with pairwise distinct right endpoints. -/
def IsPieriKBruhatChain (m : ℕ) (w u : Equiv.Perm (Fin n)) (steps : List (Fin n × Fin n)) : Prop :=
  IsKBruhatChain m w u steps ∧ (steps.map Prod.snd).Nodup

theorem isPieriKBruhatChain_def (m : ℕ) (w u : Equiv.Perm (Fin n))
    (steps : List (Fin n × Fin n)) :
    IsPieriKBruhatChain m w u steps ↔
      IsKBruhatChain m w u steps ∧ (steps.map Prod.snd).Nodup := Iff.rfl

@[simp]
theorem isPieriKBruhatChain_nil_iff {w u : Equiv.Perm (Fin n)} :
    IsPieriKBruhatChain m w u [] ↔ w = u := by
  simp [isPieriKBruhatChain_def]

/-- Bridge between `Equiv.Perm.KBruhatCover` and `IsKBruhatStep`. -/
theorem kBruhatCover_iff_exists_isKBruhatStep {w w' : Equiv.Perm (Fin n)} :
    Equiv.Perm.KBruhatCover m w w' ↔ ∃ a b : Fin n, IsKBruhatStep m w w' a b :=
  Equiv.Perm.kBruhatCover_iff

private theorem isKBruhatChain_iff_list_spec {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} :
    IsKBruhatChain m w u steps ↔
      (∀ p ∈ steps, p.1.val < m ∧ m ≤ p.2.val) ∧
      (∀ i : ℕ, i < steps.length →
        (permCoxeterSystem n).length
            (w * ((steps.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) =
          (permCoxeterSystem n).length
            (w * ((steps.take i).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1) ∧
      w * (steps.map fun p ↦ Equiv.swap p.1 p.2).prod = u := by
  induction steps generalizing w with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨by simp, by simp, by simp⟩
    · rintro ⟨_, _, heq⟩; simp only [List.map_nil, List.prod_nil, mul_one] at heq
      subst heq; exact IsKBruhatChain.nil w
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    constructor
    · intro h; cases h with
      | @cons _ w' _ _ _ _ hstep hrest =>
        obtain ⟨ha, hb, rfl, hwab, hnobet⟩ := hstep
        have hcov : Equiv.Perm.KBruhatCover m w (w * Equiv.swap a b) :=
          Equiv.Perm.kBruhatCover_iff.mpr ⟨a, b, ha, hb, rfl, hwab, hnobet⟩
        obtain ⟨hmem, hlen, heq⟩ := ih.mp hrest
        refine ⟨fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨ha, hb⟩) (hmem q),
          fun i hi ↦ ?_, by simpa [mul_assoc] using heq⟩
        cases i with
        | zero => simpa using hcov.length_eq
        | succ i =>
          simpa [List.take_succ_cons, mul_assoc] using hlen i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hmem, hlen, heq⟩
      have h0 := hlen 0 (by simp)
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one] at h0
      have hab := hmem (a, b) List.mem_cons_self
      have hcov : Equiv.Perm.KBruhatCover m w (w * Equiv.swap a b) :=
        Equiv.Perm.kBruhatCover_def m w _ |>.mpr ⟨a, b, hab.1, hab.2, rfl, h0⟩
      obtain ⟨a', b', ha', hb', hsw, hwab, hnobet⟩ := Equiv.Perm.kBruhatCover_iff.mp hcov
      obtain ⟨rfl, rfl⟩ := Equiv.Perm.KBruhatCover.unique_swap hab.1 hab.2 ha' hb' hsw
      refine IsKBruhatChain.cons ⟨hab.1, hab.2, rfl, hwab, hnobet⟩ (ih.mpr ⟨
        fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq), fun i hi ↦ ?_,
        by simpa [mul_assoc] using heq⟩)
      simpa [List.take_succ_cons, mul_assoc] using hlen (i + 1) (Nat.add_lt_add_right hi 1)

/-- Bridge between `Equiv.Perm.KBruhatLE` and `IsKBruhatChain`. -/
theorem kBruhatLE_iff_exists_isKBruhatChain {w u : Equiv.Perm (Fin n)} :
    Equiv.Perm.KBruhatLE m w u ↔ ∃ steps : List (Fin n × Fin n), IsKBruhatChain m w u steps := by
  rw [Equiv.Perm.kBruhatLE_iff_exists_list]
  exact exists_congr fun _ ↦ isKBruhatChain_iff_list_spec.symm

/-- Bridge between `Equiv.Perm.PieriKBruhat` and `IsPieriKBruhatChain`. -/
theorem pieriKBruhat_iff_exists_isPieriKBruhatChain {w u : Equiv.Perm (Fin n)} :
    Equiv.Perm.PieriKBruhat m w u ↔
      ∃ steps : List (Fin n × Fin n), IsPieriKBruhatChain m w u steps := by
  rw [Equiv.Perm.pieriKBruhat_def]
  exact exists_congr fun _ ↦ by
    rw [isPieriKBruhatChain_def, isKBruhatChain_iff_list_spec]; tauto

/-- Exact identity matching `Equiv.Perm.pieriRevSupport m w u` with the reversed-image coordinate
support set $\nu(w, u, m)$. -/
theorem pieriRevSupport_eq_image_rev_apply (m : ℕ) (w u : Equiv.Perm (Fin n)) :
    Equiv.Perm.pieriRevSupport m w u =
      (Finset.univ.filter fun k : Fin n ↦
        k.val < m ∨ (m ≤ k.val ∧ u k < w k)).image (fun k ↦ Fin.rev (w k)) := by
  ext y
  simp only [Equiv.Perm.mem_pieriRevSupport_iff, Equiv.Perm.mem_pieriSupport_iff,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨w⁻¹ y.rev, ?_, by simp⟩, fun ⟨k, hk, hky⟩ ↦ ?_⟩
  · rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simpa using h2⟩
  · have hk' : k = w⁻¹ y.rev := by rw [← hky, Fin.rev_rev]; exact (w.symm_apply_apply k).symm
    subst hk'
    rcases hk with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simpa using h2⟩

private theorem isKBruhatChain_mono_left {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (h : IsKBruhatChain m w u steps) : ∀ a : Fin n, a.val < m → w a ≤ u a := by
  induction h with
  | nil _ => intro _ _; exact le_rfl
  | @cons w _ _ a b _ hstep _ ih =>
    intro x hx; refine le_trans ?_ (ih x hx); rcases hstep with ⟨_, hbm, rfl, hwab, _⟩
    by_cases hxa : x = a
    · subst hxa; simp [hwab.le]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa (show x ≠ b from fun h ↦ by subst h; omega)]

private theorem isKBruhatChain_anti_right {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (h : IsKBruhatChain m w u steps) : ∀ b : Fin n, m ≤ b.val → u b ≤ w b := by
  induction h with
  | nil _ => intro _ _; exact le_rfl
  | @cons w _ _ a b _ hstep _ ih =>
    intro x hx; refine le_trans (ih x hx) ?_; rcases hstep with ⟨ham, _, rfl, hwab, _⟩
    by_cases hxb : x = b
    · subst hxb; simp [hwab.le]
    · simp [Equiv.swap_apply_of_ne_of_ne (show x ≠ a from fun h ↦ by subst h; omega) hxb]

private theorem countGE_swap_step {w w' : Equiv.Perm (Fin n)} {a b : Fin n}
    (hstep : IsKBruhatStep m w w' a b) (i : Fin (n + 1)) (x : ℕ) :
    countGE w' i x = countGE w i x +
      if a.val < i.val ∧ i.val ≤ b.val ∧ (w a).val < x ∧ x ≤ (w b).val then 1 else 0 := by
  rcases hstep with ⟨ham, hbm, rfl, hwab, _⟩
  by_cases hi : a.val < i.val ∧ i.val ≤ b.val
  · by_cases hx : (w a).val < x ∧ x ≤ (w b).val
    · simp only [hi, hx, and_self, ite_true, countGE_def]
      rw [show (Finset.univ.filter fun k : Fin n ↦
            k.val < i.val ∧ x ≤ ((w * Equiv.swap a b) k).val) =
          insert a (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x ≤ (w k).val) from by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hka : k = a
        · subst hka; simp [hi.1, hx.2]
        · by_cases hkb : k = b
          · subst hkb; simp only [hka, false_or]; omega
          · simp [hka, Equiv.swap_apply_of_ne_of_ne hka hkb],
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.2.1, h.2.2.2⟩ hx, add_zero, countGE_def,
        countGE_def]
      congr 1; refine Finset.filter_congr fun k _ ↦ and_congr_right fun hki ↦ ?_
      by_cases hka : k = a
      · subst hka; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have : (w k).val < (w b).val := hwab; omega
      · simp [Equiv.swap_apply_of_ne_of_ne hka (show k ≠ b from fun h ↦ by subst h; omega)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hi, add_zero, countGE_def, countGE_def]
    by_cases hbi : b.val < i.val
    · have hsw : ∀ k : Fin n, k.val < i.val → (Equiv.swap a b k).val < i.val := fun k hk ↦ by
        by_cases hka : k = a
        · subst hka; simpa using hbi
        · by_cases hkb : k = b
          · subst hkb; simp; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]; exact hk
      exact Finset.card_bij (fun k _ ↦ Equiv.swap a b k) (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hsw k hk.1, by simpa using hk.2⟩) (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨Equiv.swap a b q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw q hq.1,
            by simpa using hq.2⟩, Equiv.swap_apply_self a b q⟩)
    · congr 1; refine Finset.filter_congr fun k _ ↦ and_congr_right fun hki ↦ ?_
      simp [Equiv.swap_apply_of_ne_of_ne (show k ≠ a from fun h ↦ by subst h; omega)
        (show k ≠ b from fun h ↦ by subst h; omega)]

private theorem fixed_right_countGE_eq {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (hchain : IsKBruhatChain m w u steps) {c : Fin n} (hcm : m ≤ c.val) (hc : w c = u c)
    {i : Fin (n + 1)} (hi : i = c.castSucc ∨ i = c.succ)
    {x : ℕ} (hx : x = (w c).val ∨ x = (w c).val + 1) : countGE w i x = countGE u i x := by
  induction hchain with
  | nil _ => rfl
  | @cons w _ u a b rest hstep hrest ih =>
    rcases hstep with ⟨ham, hbm, rfl, hwab, hnobet⟩
    have hca : c ≠ a := fun h ↦ by subst h; omega
    have hwc_eq : (w * Equiv.swap a b) c = w c := le_antisymm (by
      by_cases hcb : c = b
      · subst hcb; simp [hwab.le]
      · simp [Equiv.swap_apply_of_ne_of_ne hca hcb]) (hc ▸ isKBruhatChain_anti_right hrest c hcm)
    have hcb : c ≠ b := fun h ↦ by subst h; exact hwab.ne (by simpa using hwc_eq)
    have hstep0 : countGE (w * Equiv.swap a b) i x = countGE w i x := by
      rw [countGE_swap_step ⟨ham, hbm, rfl, hwab, hnobet⟩ i x, ite_eq_right_iff.mpr fun h ↦
        absurd h ?_, add_zero]
      rintro ⟨hai, hib, hax, hxb⟩
      have hcb_lt : c < b := Fin.lt_def.mpr (by
        have : c.val ≠ b.val := fun h ↦ hcb (Fin.ext h)
        rcases hi with rfl | rfl <;> simp at hib <;> omega)
      have : (w a).val ≠ (w c).val := fun h ↦ hca (w.injective (Fin.ext h.symm))
      have : (w b).val ≠ (w c).val := fun h ↦ hcb (w.injective (Fin.ext h.symm))
      exact hnobet c (Fin.lt_def.mpr (by omega)) hcb_lt
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    rw [← hstep0]; exact ih (hwc_eq.trans hc) (by rwa [hwc_eq])

/-- **Sottile's ambient subspace bound**: for any $m$-Bruhat chain from $w$ to $u$
and any $F_\bullet \in X_w^u$, the $m$-plane $F_m$ is contained in
$\mathrm{span}_K\{e_q \mid q \in \nu\}$. -/
theorem subspace_le_span_of_isKBruhatChain (hm : m ≤ n) {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hchain : IsKBruhatChain m w u steps)
    {F : CompleteFlag K n (Fin n → K)} (hF : F ∈ richardsonVariety K w u) :
    F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ≤
      Submodule.span K (Set.range fun q :
        (Finset.univ.filter fun k : Fin n ↦
          k.val < m ∨ (m ≤ k.val ∧ u k < w k)).image (fun k ↦ Fin.rev (w k)) ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := by
  rw [← coordSubspace_eq_span]; intro v hv; rw [mem_coordSubspace_iff]; intro q hq
  let c : Fin n := w⁻¹ (Fin.rev q); have hqc : Fin.rev (w c) = q := by simp [c]
  have hcm : m ≤ c.val := by
    by_contra hlt; exact hq (Finset.mem_image.mpr ⟨c,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (not_le.mp hlt)⟩, hqc⟩)
  have hc_eq : w c = u c := le_antisymm (not_lt.mp fun hlt ↦ hq (Finset.mem_image.mpr ⟨c,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hcm, hlt⟩⟩, hqc⟩))
    (isKBruhatChain_anti_right hchain c hcm)
  have ⟨hsplit, hdim⟩ := subspace_splits_interval hF c.castSucc (Nat.le_succ _) (w c).isLt
    (fixed_right_countGE_eq hchain hcm hc_eq (Or.inl rfl) (Or.inl rfl))
    (fixed_right_countGE_eq hchain hcm hc_eq (Or.inl rfl) (Or.inr rfl))
  rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ⟨hk1, hk2, hk3⟩ ↦ by
    have : k = c := w.injective (Fin.ext (by omega)); subst this; simp at hk1),
    Submodule.finrank_eq_zero] at hdim
  rw [hdim, bot_sup_eq] at hsplit
  have hle_mc : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) ≤ c.castSucc := Fin.le_def.mpr hcm
  have hvc := F.mono hle_mc hv; rw [← hsplit] at hvc
  exact (mem_coordSubspace_iff.mp hvc.2) q (by
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not, ← hqc, Fin.rev_rev]; omega)

/-- **Sottile's ambient subspace bound via `Equiv.Perm.KBruhatLE`**: for $w \le_m u$
and any $F_\bullet \in X_w^u$, one has $F_m \le \mathrm{span}_K\{e_q \mid q \in \nu(w, u, m)\}$. -/
theorem subspace_le_span_of_kBruhatLE (hm : m ≤ n) {w u : Equiv.Perm (Fin n)}
    (h : Equiv.Perm.KBruhatLE m w u) {F : CompleteFlag K n (Fin n → K)}
    (hF : F ∈ richardsonVariety K w u) :
    F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ≤
      Submodule.span K (Set.range fun q : Equiv.Perm.pieriRevSupport m w u ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := by
  obtain ⟨steps, hchain⟩ := kBruhatLE_iff_exists_isKBruhatChain.mp h
  rw [← coordSubspace_eq_span, pieriRevSupport_eq_image_rev_apply, coordSubspace_eq_span]
  exact subspace_le_span_of_isKBruhatChain hm hchain hF

/-- Projective consequence of Sottile's ambient subspace bound: every line $L \in Z_w^u$ is
contained in $\mathrm{span}_K\{e_q \mid q \in \nu\}$. -/
theorem projectedRichardsonProj_subset_span_of_isKBruhatChain (hm : m ≤ n)
    {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (hchain : IsKBruhatChain m w u steps)
    {L : Projectivization K (Fin n → K)} (hL : L ∈ projectedRichardsonProj K m hm w u) :
    L.submodule ≤
      Submodule.span K (Set.range fun q :
        (Finset.univ.filter fun k : Fin n ↦
          k.val < m ∨ (m ≤ k.val ∧ u k < w k)).image (fun k ↦ Fin.rev (w k)) ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := by
  obtain ⟨F, hF, hLF⟩ := mem_projectedRichardsonProj_iff.mp hL
  exact hLF.trans (subspace_le_span_of_isKBruhatChain hm hchain hF)

/-- Projective ambient subspace bound for $Z_w^u$ in terms of `Equiv.Perm.KBruhatLE` and
`Equiv.Perm.pieriRevSupport`. -/
theorem projectedRichardsonProj_subset_span_pieriRevSupport (hm : m ≤ n)
    {w u : Equiv.Perm (Fin n)} (h : Equiv.Perm.KBruhatLE m w u)
    {L : Projectivization K (Fin n → K)} (hL : L ∈ projectedRichardsonProj K m hm w u) :
    L.submodule ≤
      Submodule.span K (Set.range fun q : Equiv.Perm.pieriRevSupport m w u ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := by
  obtain ⟨F, hF, hLF⟩ := mem_projectedRichardsonProj_iff.mp hL
  exact hLF.trans (subspace_le_span_of_kBruhatLE hm h hF)

/-- Coordinate support index set of Sottile's subspace $L_j$ ($j < m$). -/
def pieriSupportSet (w : Equiv.Perm (Fin n)) (steps : List (Fin n × Fin n)) (j : Fin n) :
    Finset (Fin n) :=
  insert (Fin.rev (w j)) ((steps.filter fun p ↦ p.1 = j).map (fun p ↦ Fin.rev (w p.2))).toFinset

theorem pieriSupportSet_def (w : Equiv.Perm (Fin n)) (steps : List (Fin n × Fin n)) (j : Fin n) :
    pieriSupportSet w steps j =
      insert (Fin.rev (w j))
        ((steps.filter fun p ↦ p.1 = j).map (fun p ↦ Fin.rev (w p.2))).toFinset := rfl

@[simp]
theorem pieriSupportSet_nil (w : Equiv.Perm (Fin n)) (j : Fin n) :
    pieriSupportSet w [] j = {Fin.rev (w j)} := by
  simp [pieriSupportSet_def]

variable (K) in
/-- Sottile's coordinate subspace $L_j \le K^n$ ($j < m$) attached to a Pieri $m$-Bruhat chain. -/
noncomputable def pieriSupportSubspace (w : Equiv.Perm (Fin n)) (steps : List (Fin n × Fin n))
    (j : Fin n) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun q : pieriSupportSet w steps j ↦
    (Pi.single q.1 (1 : K) : Fin n → K))

/-- Coordinate support index set of Sottile's complementary subspace $M$. -/
def pieriComplementSet (m : ℕ) (w u : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun c : Fin n ↦ m ≤ c.val ∧ w c = u c).image fun c ↦ Fin.rev (w c)

theorem pieriComplementSet_def (m : ℕ) (w u : Equiv.Perm (Fin n)) :
    pieriComplementSet m w u =
      (Finset.univ.filter fun c : Fin n ↦ m ≤ c.val ∧ w c = u c).image fun c ↦ Fin.rev (w c) := rfl

@[simp]
theorem pieriComplementSet_self (m : ℕ) (w : Equiv.Perm (Fin n)) :
    pieriComplementSet m w w =
      (Finset.univ.filter fun c : Fin n ↦ m ≤ c.val).image fun c ↦ Fin.rev (w c) := by
  simp [pieriComplementSet_def]

variable (K) in
/-- Sottile's complementary coordinate subspace $M \le K^n$. -/
noncomputable def pieriComplementSubspace (m : ℕ) (w u : Equiv.Perm (Fin n)) :
    Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun q : pieriComplementSet m w u ↦
    (Pi.single q.1 (1 : K) : Fin n → K))

theorem pieriSupportSubspace_def (w : Equiv.Perm (Fin n)) (steps : List (Fin n × Fin n))
    (j : Fin n) : pieriSupportSubspace K w steps j =
      Submodule.span K (Set.range fun q : pieriSupportSet w steps j ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := rfl

theorem pieriComplementSubspace_def (m : ℕ) (w u : Equiv.Perm (Fin n)) :
    pieriComplementSubspace K m w u =
      Submodule.span K (Set.range fun q : pieriComplementSet m w u ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := rfl

private theorem isKBruhatChain_mem_steps_bounds {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (h : IsKBruhatChain m w u steps)
    {p : Fin n × Fin n} (hp : p ∈ steps) : p.1.val < m ∧ m ≤ p.2.val := by
  induction h with
  | nil _ => simp at hp
  | @cons _ _ _ _ _ _ hstep _ ih =>
    exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨hstep.1, hstep.2.1⟩) ih

private theorem isKBruhatChain_right_fixed_iff {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (h : IsKBruhatChain m w u steps)
    {c : Fin n} (hcm : m ≤ c.val) : w c = u c ↔ c ∉ steps.map Prod.snd := by
  induction h with
  | nil _ => simp
  | @cons w _ u a b rest hstep hrest ih =>
    rcases hstep with ⟨ham, hbm, rfl, hwab, _⟩
    simp only [List.map_cons, List.mem_cons, not_or]
    by_cases hcb : c = b
    · subst hcb
      have hlt := lt_of_le_of_lt (isKBruhatChain_anti_right hrest c hcm) (by simpa using hwab)
      exact ⟨fun heq ↦ absurd heq.symm hlt.ne, fun h ↦ absurd rfl h.1⟩
    · have hwc : (w * Equiv.swap a b) c = w c := by
        simp [Equiv.swap_apply_of_ne_of_ne (show c ≠ a from fun h ↦ by subst h; omega) hcb]
      rw [← hwc, ih]; exact ⟨fun hnot ↦ ⟨hcb, hnot⟩, And.right⟩

/-- Exact dimension of $L_j$: $\dim_K L_j = 1 + |\{r \mid a_r = j\}|$. -/
theorem finrank_pieriSupportSubspace {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps)
    {j : Fin n} (hj : j.val < m) :
    Module.finrank K (pieriSupportSubspace K w steps j) =
      1 + (steps.filter fun p ↦ p.1 = j).length := by
  rw [pieriSupportSubspace_def, ← coordSubspace_eq_span, finrank_coordSubspace, pieriSupportSet]
  have hnotmem : Fin.rev (w j) ∉
      ((steps.filter fun p ↦ p.1 = j).map fun p ↦ Fin.rev (w p.2)).toFinset := by
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rintro ⟨p, ⟨hp, _⟩, heq⟩
    have hbm := (isKBruhatChain_mem_steps_bounds hpieri.1 hp).2
    rw [w.injective (Fin.rev_injective heq)] at hbm; omega
  rw [Finset.card_insert_of_notMem hnotmem, add_comm]; congr 1
  have hnodup : ((steps.filter fun p ↦ p.1 = j).map fun p ↦ Fin.rev (w p.2)).Nodup := by
    rw [show ((steps.filter fun p ↦ p.1 = j).map fun p ↦ Fin.rev (w p.2)) =
        ((steps.filter fun p ↦ p.1 = j).map Prod.snd).map (fun x ↦ Fin.rev (w x)) from by
      rw [List.map_map]; rfl]
    exact (hpieri.2.sublist (List.filter_sublist.map Prod.snd)).map
      (Fin.rev_injective.comp w.injective)
  rw [List.toFinset_card_of_nodup hnodup, List.length_map]

/-- $\bigsqcup_{j < m} L_j = \mathrm{span}_K\{e_q \mid q \in \nu\}$. -/
theorem iSup_pieriSupportSubspace_eq_span {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps) :
    (⨆ j : {j : Fin n // j.val < m}, pieriSupportSubspace K w steps j.1) =
      Submodule.span K (Set.range fun q :
        (Finset.univ.filter fun k : Fin n ↦
          k.val < m ∨ (m ≤ k.val ∧ u k < w k)).image (fun k ↦ Fin.rev (w k)) ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := by
  have hS_union : ∀ q : Fin n, q ∈ ((Finset.univ.filter fun k : Fin n ↦
        k.val < m ∨ (m ≤ k.val ∧ u k < w k)).image fun k ↦ Fin.rev (w k)) ↔
      ∃ j : {j : Fin n // j.val < m}, q ∈ pieriSupportSet w steps j.1 := fun q ↦ by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pieriSupportSet,
      Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hkm | ⟨hkm, huk⟩, rfl⟩
      · exact ⟨⟨k, hkm⟩, Or.inl rfl⟩
      · have hmem_snd : k ∈ steps.map Prod.snd := by
          by_contra hnot
          exact huk.ne ((isKBruhatChain_right_fixed_iff hpieri.1 hkm).mpr hnot).symm
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hmem_snd
        exact ⟨⟨a, (isKBruhatChain_mem_steps_bounds hpieri.1 hab).1⟩,
          Or.inr ⟨(a, b), ⟨hab, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨j, hj⟩, rfl | ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩⟩
      · exact ⟨j, Or.inl hj, rfl⟩
      · have hbm := (isKBruhatChain_mem_steps_bounds hpieri.1 hab).2
        exact ⟨b, Or.inr ⟨hbm, lt_of_le_of_ne (isKBruhatChain_anti_right hpieri.1 b hbm) fun heq ↦
          (isKBruhatChain_right_fixed_iff hpieri.1 hbm).mp heq.symm
            (List.mem_map.mpr ⟨(a, b), hab, rfl⟩)⟩, rfl⟩
  refine le_antisymm (iSup_le fun j ↦ Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨⟨q.1, (hS_union q.1).mpr ⟨j, q.2⟩⟩, rfl⟩
  · rintro _ ⟨q, rfl⟩; obtain ⟨j, hjq⟩ := (hS_union q.1).mp q.2
    exact le_iSup (fun j : {j : Fin n // j.val < m} ↦ pieriSupportSubspace K w steps j.1) j
      (Submodule.subset_span ⟨⟨q.1, hjq⟩, rfl⟩)

/-- $\bigsqcup_{j < m} L_j = \mathrm{span}_K\{e_q \mid q \in \nu(w, u, m)\}$ in terms of
`Equiv.Perm.pieriRevSupport`. -/
theorem iSup_pieriSupportSubspace_eq_span_pieriRevSupport {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps) :
    (⨆ j : {j : Fin n // j.val < m}, pieriSupportSubspace K w steps j.1) =
      Submodule.span K (Set.range fun q : Equiv.Perm.pieriRevSupport m w u ↦
        (Pi.single q.1 (1 : K) : Fin n → K)) := by
  rw [← coordSubspace_eq_span, pieriRevSupport_eq_image_rev_apply, coordSubspace_eq_span]
  exact iSup_pieriSupportSubspace_eq_span hpieri

/-- $\bigl(\bigsqcup_{j < m} L_j\bigr) \sqcup M = \top$. -/
theorem iSup_pieriSupportSubspace_sup_complement {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps) :
    (⨆ j : {j : Fin n // j.val < m}, pieriSupportSubspace K w steps j.1) ⊔
        pieriComplementSubspace K m w u = ⊤ := by
  rw [iSup_pieriSupportSubspace_eq_span hpieri, pieriComplementSubspace_def,
    ← coordSubspace_eq_span, ← coordSubspace_eq_span, coordSubspace_sup, ← coordSubspace_top]
  congr 1; ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true, pieriComplementSet,
    Finset.mem_image, Finset.mem_filter, true_and]
  let k : Fin n := w⁻¹ (Fin.rev q); have hqk : Fin.rev (w k) = q := by simp [k]
  by_cases hkm : k.val < m
  · exact Or.inl ⟨k, Or.inl hkm, hqk⟩
  · exact (lt_or_eq_of_le (isKBruhatChain_anti_right hpieri.1 k (not_lt.mp hkm))).elim
      (fun hlt ↦ Or.inl ⟨k, Or.inr ⟨not_lt.mp hkm, hlt⟩, hqk⟩)
      (fun heq ↦ Or.inr ⟨k, ⟨not_lt.mp hkm, heq.symm⟩, hqk⟩)

/-- $\bigsqcup_{j < m} L_j$ and $M$ are disjoint. -/
theorem disjoint_iSup_pieriSupportSubspace_complement {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps) :
    Disjoint (⨆ j : {j : Fin n // j.val < m}, pieriSupportSubspace K w steps j.1)
      (pieriComplementSubspace K m w u) := by
  rw [iSup_pieriSupportSubspace_eq_span hpieri, pieriComplementSubspace_def,
    ← coordSubspace_eq_span, ← coordSubspace_eq_span, disjoint_iff, coordSubspace_inf,
    ← coordSubspace_bot]
  congr 1; ext q
  simp only [Finset.mem_inter, pieriComplementSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨c₁, hc₁, rfl⟩ ⟨c₂, ⟨hc₂m, hc₂eq⟩, heq⟩
  have h12 : c₂ = c₁ := w.injective (Fin.rev_injective heq); subst h12
  exact hc₁.elim (fun _ ↦ by omega) (fun h ↦ h.2.ne hc₂eq.symm)

/-- The subspaces $L_j$ ($j < m$) are pairwise disjoint. -/
theorem disjoint_pieriSupportSubspace {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps)
    {j₁ j₂ : Fin n} (hj₁ : j₁.val < m) (hj₂ : j₂.val < m) (hne : j₁ ≠ j₂) :
    Disjoint (pieriSupportSubspace K w steps j₁) (pieriSupportSubspace K w steps j₂) := by
  rw [pieriSupportSubspace_def, pieriSupportSubspace_def, ← coordSubspace_eq_span,
    ← coordSubspace_eq_span, disjoint_iff, coordSubspace_inf, ← coordSubspace_bot]
  congr 1; ext q
  simp only [Finset.mem_inter, pieriSupportSet, Finset.mem_insert, List.mem_toFinset,
    List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.notMem_empty, iff_false, not_and]
  rintro (rfl | ⟨p₁, ⟨hp₁, ha₁⟩, rfl⟩) (hq2 | ⟨p₂, ⟨hp₂, ha₂⟩, heq₂⟩)
  · exact hne (w.injective (Fin.rev_injective hq2))
  · have := (isKBruhatChain_mem_steps_bounds hpieri.1 hp₂).2
    rw [w.injective (Fin.rev_injective heq₂)] at this; omega
  · have := (isKBruhatChain_mem_steps_bounds hpieri.1 hp₁).2
    rw [w.injective (Fin.rev_injective hq2)] at this; omega
  · have hp12 : p₁.2 = p₂.2 := w.injective (Fin.rev_injective heq₂.symm)
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
    have hi : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hpieri.2)
      (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) (by simpa using hp12))
    subst hi; exact hne (ha₁.symm.trans ha₂)

private theorem pieri_eq_fst_of_eq_snd {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (hpieri : IsPieriKBruhatChain m w u steps) {a₁ a₂ b : Fin n}
    (h1 : (a₁, b) ∈ steps) (h2 : (a₂, b) ∈ steps) : a₁ = a₂ := by
  obtain ⟨i₁, hi₁, hg1⟩ := List.getElem_of_mem h1
  obtain ⟨i₂, hi₂, hg2⟩ := List.getElem_of_mem h2
  have hi : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hpieri.2)
    (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) (by simp [hg1, hg2]))
  subst hi; exact (Prod.mk.inj (hg1.symm.trans hg2)).1

private theorem pieri_step_vals {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (hpieri : IsPieriKBruhatChain m w u steps) :
    (∀ p ∈ steps, w p.1 ≤ u p.2 ∧ u p.2 < w p.2 ∧ w p.2 ≤ u p.1) ∧
    (∀ (i : Fin (n + 1)) (x : ℕ), countGE u i x = countGE w i x +
      (steps.filter fun p ↦ p.1.val < i.val ∧ i.val ≤ p.2.val ∧
        (u p.2).val < x ∧ x ≤ (w p.2).val).length) ∧
    (∀ p ∈ steps, ∀ c : Fin n, m ≤ c.val → c ∉ steps.map Prod.snd → c < p.2 →
      ¬ (u p.2 < w c ∧ w c < w p.2)) ∧
    (∀ c : Fin n, c.val < m → ∀ x : Fin n, w c < x → x ≤ u c →
      ∃ b : Fin n, (c, b) ∈ steps ∧ u b < x ∧ x ≤ w b) := by
  rcases hpieri with ⟨hchain, hnodup⟩
  induction hchain with
  | nil w =>
    exact ⟨by simp, fun _ _ ↦ by simp, by simp,
      fun _ _ _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _)⟩
  | @cons w _ u a b rest hstep hrest ih =>
    rcases hstep with ⟨ham, hbm, rfl, hwab, hnobet⟩
    rcases List.nodup_cons.mp (List.map_cons ▸ hnodup) with ⟨hb_notmem, hnodup_rest⟩
    have hbu : u b = w a := by
      simpa using ((isKBruhatChain_right_fixed_iff hrest hbm).mpr hb_notmem).symm
    have hrest_wb : ∀ p ∈ rest, (w * Equiv.swap a b) p.2 = w p.2 := fun p hp ↦ by
      have hne_b : p.2 ≠ b := fun h ↦ hb_notmem (List.mem_map.mpr ⟨p, hp, h⟩)
      have hne_a : p.2 ≠ a := fun h ↦ by
        have := (isKBruhatChain_mem_steps_bounds hrest hp).2; rw [h] at this; omega
      simp [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hnodup_rest
    refine ⟨fun p hp ↦ ?_, fun i x ↦ ?_, fun p hp c hcm hcnot hcp ↦ ?_, fun c hcm x h1 h2 ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨hbu.symm.le, hbu ▸ hwab, by simpa using isKBruhatChain_mono_left hrest a ham⟩
      · have ⟨h1, h2, h3⟩ := ih1 p hmem; rw [hrest_wb p hmem] at h2 h3
        refine ⟨le_trans ?_ h1, h2, h3⟩
        by_cases hpa : p.1 = a
        · subst hpa; simp [hwab.le]
        · have hpb : p.1 ≠ b := fun h ↦ by
            have := (isKBruhatChain_mem_steps_bounds hrest hmem).1; rw [h] at this; omega
          simp [Equiv.swap_apply_of_ne_of_ne hpa hpb]
    · rw [ih2 i x, countGE_swap_step ⟨ham, hbm, rfl, hwab, hnobet⟩ i x, List.filter_cons,
        List.filter_congr fun p hp ↦ by rw [hrest_wb p hp], hbu]
      by_cases hcond : a.val < i.val ∧ i.val ≤ b.val ∧ (w a).val < x ∧ x ≤ (w b).val
      · simp [hcond]; omega
      · simp [hcond]
    · simp only [List.map_cons, List.mem_cons, not_or] at hcnot
      have hwc : (w * Equiv.swap a b) c = w c := by
        simp [Equiv.swap_apply_of_ne_of_ne (show c ≠ a from fun h ↦ by subst h; omega) hcnot.1]
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hbu]; exact hnobet c (Fin.lt_def.mpr (by omega)) hcp
      · rw [← hrest_wb p hmem, ← hwc]; exact ih3 p hmem c hcm hcnot.2 hcp
    · by_cases hca : c = a
      · subst hca
        by_cases hxb : x ≤ w b
        · exact ⟨b, List.mem_cons_self, hbu ▸ h1, hxb⟩
        · obtain ⟨b', hb', h1', h2'⟩ := ih4 c hcm x (by simpa using not_le.mp hxb) h2
          exact ⟨b', List.mem_cons_of_mem _ hb', h1', hrest_wb (c, b') hb' ▸ h2'⟩
      · have hwc : (w * Equiv.swap a b) c = w c := by
          simp [Equiv.swap_apply_of_ne_of_ne hca (show c ≠ b from fun h ↦ by subst h; omega)]
        obtain ⟨b', hb', h1', h2'⟩ := ih4 c hcm x (hwc ▸ h1) h2
        exact ⟨b', List.mem_cons_of_mem _ hb', h1', hrest_wb (c, b') hb' ▸ h2'⟩

private theorem pieri_laminar {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (hpieri : IsPieriKBruhatChain m w u steps) :
    (∀ p ∈ steps, ∀ c : Fin n, c.val < m → c ≠ p.1 →
      ((u p.2 < w c ∧ w c < w p.2) ∨ (u p.2 < u c ∧ u c < w p.2)) →
      c < p.1 ∧ u p.2 < w c ∧ u c < w p.2) ∧
    (∀ p₁ ∈ steps, ∀ p₂ ∈ steps, p₁.2 ≠ p₂.2 →
      ((u p₁.2 < u p₂.2 ∧ u p₂.2 < w p₁.2) ∨ (u p₁.2 < w p₂.2 ∧ w p₂.2 < w p₁.2)) →
      p₂.1 < p₁.1 ∧ p₁.2 < p₂.2 ∧ u p₁.2 < u p₂.2 ∧ w p₂.2 < w p₁.2) := by
  rcases hpieri with ⟨hchain, hnodup⟩
  induction hchain with
  | nil w => exact ⟨by simp, by simp⟩
  | @cons w _ u a b rest hstep hrest ih =>
    rcases hstep with ⟨ham, hbm, rfl, hwab, hnobet⟩
    rcases List.nodup_cons.mp (List.map_cons ▸ hnodup) with ⟨hb_notmem, hnodup_rest⟩
    have hbu : u b = w a := by
      simpa using ((isKBruhatChain_right_fixed_iff hrest hbm).mpr hb_notmem).symm
    have hrest_wb : ∀ p ∈ rest, (w * Equiv.swap a b) p.2 = w p.2 := fun p hp ↦ by
      have hne_b : p.2 ≠ b := fun h ↦ hb_notmem (List.mem_map.mpr ⟨p, hp, h⟩)
      have hne_a : p.2 ≠ a := fun h ↦ by
        have := (isKBruhatChain_mem_steps_bounds hrest hp).2; rw [h] at this; omega
      simp [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
    have hrest_wc : ∀ c : Fin n, c.val < m → c ≠ a → (w * Equiv.swap a b) c = w c :=
      fun c hcm hca ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne hca (show c ≠ b from fun h ↦ by subst h; omega)]
    have ⟨r1, _, r3, r4⟩ := pieri_step_vals ⟨hrest, hnodup_rest⟩
    have ⟨ih1, ih2⟩ := ih hnodup_rest
    have hstep_contra : ∀ (c b₂ : Fin n), (c, b₂) ∈ rest → u b₂ < w a →
        w a ≤ (w * Equiv.swap a b) b₂ → w b₂ < w b → False := by
      intro c b₂ hb₂ hlb₂ hrb₂ hrb₂_lt
      have hb₂m : m ≤ b₂.val := (isKBruhatChain_mem_steps_bounds hrest hb₂).2
      have hne : b₂ ≠ b := fun h ↦ hb_notmem (List.mem_map.mpr ⟨(c, b₂), hb₂, h⟩)
      have hwb₂ : (w * Equiv.swap a b) b₂ = w b₂ := hrest_wb (c, b₂) hb₂
      have hwa_lt : w a < w b₂ := lt_of_le_of_ne (hwb₂ ▸ hrb₂) fun h ↦ by
        have hab₂ := w.injective h; subst hab₂; omega
      exact (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ hnobet b₂ (Fin.lt_def.mpr (by omega)) hlt ⟨hwa_lt, hrb₂_lt⟩)
        (fun hgt ↦ r3 (c, b₂) hb₂ b hbm hb_notmem hgt
          ⟨by simpa using hlb₂, by simpa [hwb₂] using hwa_lt⟩)
    have hno_cross : ∀ c : Fin n, c.val < m → c ≠ a → w c < w a → ¬ (w a < u c ∧ u c < w b) := by
      intro c hcm hca hwc ⟨h1, h2⟩
      obtain ⟨b₂, hb₂, hlb₂, hrb₂⟩ := r4 c hcm (w a) (by rwa [hrest_wc c hcm hca]) h1.le
      exact hstep_contra c b₂ hb₂ hlb₂ hrb₂
        ((hrest_wb (c, b₂) hb₂ ▸ (r1 (c, b₂) hb₂).2.2).trans_lt h2)
    have hno_cross' : ∀ (a₁ b₁ : Fin n), (a₁, b₁) ∈ rest → a₁ ≠ a → w a < u b₁ → u b₁ < w b →
        a < a₁ → False := by
      intro a₁ b₁ hp₁ ha₁ h1 h2 haa₁
      have ha₁m : a₁.val < m := (isKBruhatChain_mem_steps_bounds hrest hp₁).1
      have hwa₁_lt : w a₁ < w a := lt_of_le_of_ne (by
        by_contra hgt; push Not at hgt
        have hwa₁_le : w a₁ ≤ u b₁ := by simpa [hrest_wc a₁ ha₁m ha₁] using (r1 (a₁, b₁) hp₁).1
        exact hnobet a₁ haa₁ (Fin.lt_def.mpr (by omega)) ⟨hgt, hwa₁_le.trans_lt h2⟩)
        (fun h ↦ ha₁ (w.injective h))
      obtain ⟨b₂, hb₂, hlb₂, hrb₂⟩ := r4 a₁ ha₁m (w a) (by rwa [hrest_wc a₁ ha₁m ha₁])
        ((h1.le.trans (r1 (a₁, b₁) hp₁).2.1.le).trans (r1 (a₁, b₁) hp₁).2.2)
      refine hstep_contra a₁ b₂ hb₂ hlb₂ hrb₂ ?_
      by_contra hge; push Not at hge
      have hne_b₁ : b₂ ≠ b₁ := fun h ↦ by subst h; exact (hlb₂.trans h1).false
      exact lt_irrefl a₁ (ih2 (a₁, b₂) hb₂ (a₁, b₁) hp₁ hne_b₁
        (Or.inl ⟨hlb₂.trans h1, h2.trans_le (hrest_wb (a₁, b₂) hb₂ ▸ hge)⟩)).1
    have hP1 : ∀ p ∈ (a, b) :: rest, ∀ c : Fin n, c.val < m → c ≠ p.1 →
        ((u p.2 < w c ∧ w c < w p.2) ∨ (u p.2 < u c ∧ u c < w p.2)) →
        c < p.1 ∧ u p.2 < w c ∧ u c < w p.2 := by
      intro p hp c hcm hcp hcond
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hbu] at hcond ⊢
        have hwc_in : w a < w c ∧ w c < w b := hcond.elim id fun h ↦
          ⟨lt_of_le_of_ne (not_lt.mp fun hlt ↦ hno_cross c hcm hcp hlt h)
            (fun he ↦ hcp (w.injective he.symm)),
           (hrest_wc c hcm hcp ▸ isKBruhatChain_mono_left hrest c hcm).trans_lt h.2⟩
        have hca : c < a := lt_of_le_of_ne (not_lt.mp fun hgt ↦
          hnobet c hgt (Fin.lt_def.mpr (by omega)) hwc_in) hcp
        refine ⟨hca, hwc_in.1, not_le.mp fun hge ↦ ?_⟩
        obtain ⟨b₂, hb₂, hlb₂, hrb₂⟩ := r4 c hcm (w b)
          (by rw [hrest_wc c hcm hcp]; exact hwc_in.2) hge
        have hlt_rb : w b < (w * Equiv.swap a b) b₂ := lt_of_le_of_ne hrb₂ fun h ↦ by
          have hab₂ : a = b₂ := (w * Equiv.swap a b).injective (by simpa using h)
          have hb₂m : m ≤ b₂.val := (isKBruhatChain_mem_steps_bounds hrest hb₂).2
          subst hab₂; omega
        exact (hca.trans (ih1 (c, b₂) hb₂ a ham hcp.symm
          (Or.inl ⟨by simpa using hlb₂, by simpa using hlt_rb⟩)).1).false
      · by_cases hca : c = a
        · subst hca
          have hne_b : p.2 ≠ b := fun h ↦ hb_notmem (List.mem_map.mpr ⟨p, hmem, h⟩)
          have hwp : (w * Equiv.swap c b) p.2 = w p.2 := hrest_wb p hmem
          rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hpb : p.2 < b := lt_of_le_of_ne (not_lt.mp fun hge ↦
              r3 p hmem b hbm hb_notmem hge ⟨by simpa using h1, by rw [hwp]; simpa using h2⟩) hne_b
            have hwb_lt : w b < w p.2 := lt_of_le_of_ne (not_lt.mp fun hge ↦
              hnobet p.2 (Fin.lt_def.mpr (by
                have := (isKBruhatChain_mem_steps_bounds hrest hmem).2; omega)) hpb ⟨h2, hge⟩)
              (fun h ↦ hne_b (w.injective h.symm))
            have hih := ih1 p hmem c hcm hcp
              (Or.inl ⟨by simpa using h1.trans hwab, by rw [hwp]; simpa using hwb_lt⟩)
            exact ⟨hih.1, h1, hwp ▸ hih.2.2⟩
          · have hih := ih1 p hmem c hcm hcp (Or.inr ⟨h1, hwp ▸ h2⟩)
            exact ⟨hih.1, lt_of_le_of_ne (not_lt.mp fun hgt ↦
              hno_cross' p.1 p.2 hmem hcp.symm hgt (by simpa using hih.2.1) hih.1)
              (fun h ↦ hne_b (u.injective (h.trans hbu.symm))), h2⟩
        · have hwp := hrest_wb p hmem; have hwc := hrest_wc c hcm hca
          have hih := ih1 p hmem c hcm hcp (by rwa [hwp, hwc])
          exact ⟨hih.1, hwc ▸ hih.2.1, hwp ▸ hih.2.2⟩
    refine ⟨hP1, fun p₁ hp₁ p₂ hp₂ hne hcond ↦ ?_⟩
    rcases List.mem_cons.mp hp₁ with rfl | hm₁ <;> rcases List.mem_cons.mp hp₂ with rfl | hm₂
    · exact absurd rfl hne
    · have hwp₂ := hrest_wb p₂ hm₂
      have hp₂_bounds := isKBruhatChain_mem_steps_bounds hrest hm₂
      have ha_ne : p₂.1 ≠ a := fun h ↦ by
        have hle : w b ≤ u p₂.2 := by simpa [h] using (r1 p₂ hm₂).1
        exact hcond.elim (fun h' ↦ (hle.trans_lt h'.2).false)
          (fun h' ↦ ((hle.trans (r1 p₂ hm₂).2.1.le).trans_lt (hwp₂ ▸ h'.2)).false)
      have hwb_in : w a < w p₂.2 ∧ w p₂.2 < w b := by
        rw [hbu] at hcond; rcases hcond with ⟨h1, h2⟩ | h
        · refine ⟨h1.trans (hwp₂ ▸ (r1 p₂ hm₂).2.1),
            lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) (fun he ↦ hne (w.injective he.symm))⟩
          exact hno_cross' p₂.1 p₂.2 hm₂ ha_ne h1 h2
            (ih1 p₂ hm₂ a ham ha_ne.symm (Or.inl ⟨by simpa using h2, by simpa [hwp₂] using hgt⟩)).1
        · exact h
      have hbb₂ : b < p₂.2 := lt_of_le_of_ne (not_lt.mp fun hge ↦
        hnobet p₂.2 (Fin.lt_def.mpr (by omega)) hge hwb_in) hne
      have hub_lt : u b < u p₂.2 := lt_of_le_of_ne (not_lt.mp fun hgt ↦
        r3 p₂ hm₂ b hbm hb_notmem hbb₂ ⟨by simpa [hbu] using hgt, by simpa [hwp₂] using hwb_in.1⟩)
        (fun h ↦ hne (u.injective h))
      have hwa₂ : w a < w p₂.1 := lt_of_le_of_ne (not_lt.mp fun hgt ↦
        hno_cross p₂.1 hp₂_bounds.1 ha_ne hgt
          ⟨hbu ▸ (hub_lt.trans (r1 p₂ hm₂).2.1).trans_le (r1 p₂ hm₂).2.2, not_le.mp fun hge ↦ by
            obtain ⟨b₁, hb₁, hlb₁, hrb₁⟩ := r4 p₂.1 hp₂_bounds.1 (w b)
              (by rw [hrest_wc p₂.1 hp₂_bounds.1 ha_ne]; exact hgt.trans hwab) hge
            have hne_b₁ : b₁ ≠ b := fun h ↦ hb_notmem (List.mem_map.mpr ⟨(p₂.1, b₁), hb₁, h⟩)
            have hrb₁' : w b < (w * Equiv.swap a b) b₁ := lt_of_le_of_ne hrb₁ fun h ↦
              hne_b₁ (w.injective (hrest_wb (p₂.1, b₁) hb₁ ▸ h).symm)
            exact hno_cross' p₂.1 p₂.2 hm₂ ha_ne (hbu ▸ hub_lt)
              ((r1 p₂ hm₂).2.1.trans (hwp₂ ▸ hwb_in.2))
              (ih1 (p₂.1, b₁) hb₁ a ham ha_ne.symm
                (Or.inl ⟨by simpa using hlb₁, by simpa using hrb₁'⟩)).1⟩)
        (fun h ↦ ha_ne (w.injective h.symm))
      exact ⟨(hP1 (a, b) List.mem_cons_self p₂.1 hp₂_bounds.1 ha_ne (Or.inl ⟨hbu ▸ hwa₂,
          (hrest_wc p₂.1 hp₂_bounds.1 ha_ne ▸ (r1 p₂ hm₂).1).trans_lt
            ((r1 p₂ hm₂).2.1.trans_le (hwp₂ ▸ hwb_in.2.le))⟩)).1, hbb₂, hub_lt, hwb_in.2⟩
    · have hwp₁ := hrest_wb p₁ hm₁
      have ha_ne : a ≠ p₁.1 := fun h ↦ by
        have hle : w b ≤ u p₁.2 := by simpa [h] using (r1 p₁ hm₁).1
        exact hcond.elim (fun h' ↦ ((hle.trans_lt h'.1).trans (hbu ▸ hwab)).false)
          (fun h' ↦ (hle.trans_lt h'.1).false)
      have hwb_le_ua : w b ≤ u a := by simpa using isKBruhatChain_mono_left hrest a ham
      have hih : a < p₁.1 ∧ u p₁.2 < w a ∧ u a < w p₁.2 := hcond.elim
        (fun h ↦ hP1 p₁ (List.mem_cons_of_mem _ hm₁) a ham ha_ne (Or.inl ⟨hbu ▸ h.1, hbu ▸ h.2⟩))
        (fun h ↦ hP1 p₁ (List.mem_cons_of_mem _ hm₁) a ham ha_ne (Or.inr ⟨h.1.trans_le hwb_le_ua,
          hwp₁ ▸ (ih1 p₁ hm₁ a ham ha_ne
            (Or.inl ⟨by simpa using h.1, by simpa [hwp₁] using h.2⟩)).2.2⟩))
      have hpb : p₁.2 < b := lt_of_le_of_ne (not_lt.mp fun hge ↦
        r3 p₁ hm₁ b hbm hb_notmem hge ⟨by simpa using hih.2.1,
          by rw [hwp₁]; simpa using hwab.trans (hwb_le_ua.trans_lt hih.2.2)⟩) hne
      exact ⟨hih.1, hpb, hbu ▸ hih.2.1, hwb_le_ua.trans_lt hih.2.2⟩
    · have hwp₁ := hrest_wb p₁ hm₁; have hwp₂ := hrest_wb p₂ hm₂
      have hih := ih2 p₁ hm₁ p₂ hm₂ hne (by rwa [hwp₁, hwp₂])
      exact ⟨hih.1, hih.2.1, hih.2.2.1, hwp₁ ▸ hwp₂ ▸ hih.2.2.2⟩

private theorem pieri_desc_of_lt {w u : Equiv.Perm (Fin n)} {steps : List (Fin n × Fin n)}
    (hpieri : IsPieriKBruhatChain m w u steps) {k q : Fin n} (hk : k.val < m) (hq : q.val < m)
    (hlt : w k < w q) (hle : w q ≤ u k) : q < k ∧ u q ≤ u k := by
  have ⟨hs1, _, _, hs4⟩ := pieri_step_vals hpieri
  have ⟨hl1, _⟩ := pieri_laminar hpieri
  obtain ⟨b, hb, hlb, hrb⟩ := hs4 k hk (w q) hlt hle
  have hrb' : w q < w b := lt_of_le_of_ne hrb fun h ↦ by
    have hqb := w.injective h
    have hbm : m ≤ b.val := (isKBruhatChain_mem_steps_bounds hpieri.1 hb).2
    subst hqb; omega
  have h := hl1 (k, b) hb q hq (fun he ↦ hlt.ne (he ▸ rfl)) (Or.inl ⟨hlb, hrb'⟩)
  exact ⟨h.1, h.2.2.le.trans (hs1 (k, b) hb).2.2⟩

private theorem subspace_splits_pieri_interval {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps) (hm : m ≤ n)
    {F : CompleteFlag K n (Fin n → K)} (hF : F ∈ richardsonVariety K w u)
    {k : Fin n} (hk : k.val < m) :
    let W := Finset.univ.filter fun q : Fin n ↦
      (w k).val ≤ (Fin.rev q).val ∧ (Fin.rev q).val ≤ (u k).val
    let Desc := Finset.univ.filter fun c : Fin n ↦ c.val < m ∧ w k ≤ w c ∧ u c ≤ u k
    (F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ⊓ coordSubspace K W) ⊔
      (F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ⊓ coordSubspace K Wᶜ) =
      F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ∧
    Module.finrank K ↥(F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ⊓ coordSubspace K W) = Desc.card := by
  intro W Desc
  have ⟨hs1, hs2, _, hs4⟩ := pieri_step_vals hpieri
  have ⟨hl1, hl2⟩ := pieri_laminar hpieri
  have hwuk : w k ≤ u k := isKBruhatChain_mono_left hpieri.1 k hk
  let ancBs : Finset (Fin n) :=
    ((steps.filter fun p ↦ u p.2 < w k ∧ u k < w p.2).map Prod.snd).toFinset
  let rVal : ℕ := ancBs.sup (fun b ↦ b.val + 1)
  let ik : Fin (n + 1) := ⟨max m rVal, by
    have : rVal ≤ n := Finset.sup_le fun b _ ↦ b.isLt; omega⟩
  have hno_step_at : ∀ (i : Fin (n + 1)) (x : ℕ),
      (i = k.succ ∨ i = ik) → (x = (w k).val ∨ x = (u k).val + 1) →
      countGE w i x = countGE u i x := by
    intro i x hi hx; rw [hs2 i x]; symm
    rw [add_eq_left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp; simp only [decide_eq_true_eq]; rintro ⟨h1, h2, h3, h4⟩
    have hp_bounds := isKBruhatChain_mem_steps_bounds hpieri.1 hp
    have hpa : p.1 ≠ k := fun h ↦ by subst h; have := hs1 p hp; rcases hx with rfl | rfl <;> omega
    have hbetween : (u p.2 < w k ∧ w k < w p.2) ∨ (u p.2 < u k ∧ u k < w p.2) := by
      rcases hx with rfl | rfl
      · exact Or.inl ⟨Fin.lt_def.mpr h3, lt_of_le_of_ne h4 fun he ↦ by
          have hkp := w.injective he; subst hkp; omega⟩
      · exact Or.inr ⟨lt_of_le_of_ne (by omega) fun he ↦ by
          have hkp := u.injective he; subst hkp; omega, Fin.lt_def.mpr (by omega)⟩
    have ⟨hkp, hlt1, hlt2⟩ := hl1 p hp k hk hpa.symm hbetween
    rcases hi with rfl | rfl
    · have : k.val < p.1.val := hkp; simp at h1; omega
    · have hle_r : p.2.val + 1 ≤ rVal := Finset.le_sup (f := fun b : Fin n ↦ b.val + 1)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_filter.mpr
          ⟨hp, decide_eq_true_eq.mpr ⟨hlt1, hlt2⟩⟩, rfl⟩))
      have : rVal ≤ ik.val := le_max_right m rVal; omega
  have hW_eq : W = Finset.univ.filter fun q : Fin n ↦
      (w k).val ≤ (Fin.rev q).val ∧ (Fin.rev q).val < (u k).val + 1 :=
    Finset.filter_congr fun q _ ↦ by omega
  have ⟨_, hfin_k⟩ := subspace_splits_interval hF k.succ (by omega) (u k).isLt
    (hno_step_at k.succ (w k).val (Or.inl rfl) (Or.inl rfl))
    (hno_step_at k.succ ((u k).val + 1) (Or.inl rfl) (Or.inr rfl))
  have ⟨hsplit_i, hfin_i⟩ := subspace_splits_interval hF ik (by omega) (u k).isLt
    (hno_step_at ik (w k).val (Or.inr rfl) (Or.inl rfl))
    (hno_step_at ik ((u k).val + 1) (Or.inr rfl) (Or.inr rfl))
  rw [← hW_eq] at hfin_k hsplit_i hfin_i
  have hdesc_eq : (Finset.univ.filter fun q : Fin n ↦
      q.val < k.succ.val ∧ (w k).val ≤ (w q).val ∧ (w q).val < (u k).val + 1) = Desc := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Desc, Fin.val_succ, Fin.le_def]
    refine ⟨fun ⟨hq1, hq2, hq3⟩ ↦ ⟨by omega, hq2, ?_⟩, fun ⟨hqm, hq2, hq3⟩ ↦ ⟨?_, hq2, ?_⟩⟩
    · by_cases hqk : q = k
      · subst hqk; exact le_rfl
      · exact (pieri_desc_of_lt hpieri hk (by omega)
          (lt_of_le_of_ne hq2 fun h ↦ hqk (w.injective h.symm)) (Fin.le_def.mpr (by omega))).2
    · by_cases hqk : q = k
      · subst hqk; omega
      · have hlt := (pieri_desc_of_lt hpieri hk hqm
          (lt_of_le_of_ne hq2 fun h ↦ hqk (w.injective h.symm))
          ((isKBruhatChain_mono_left hpieri.1 q hqm).trans hq3)).1
        have : q.val < k.val := hlt; omega
    · have : (w q).val ≤ (u q).val := isKBruhatChain_mono_left hpieri.1 q hqm; omega
  let Mk : Finset (Fin n) := (Finset.univ.filter fun c : Fin n ↦
    m ≤ c.val ∧ c.val < ik.val ∧ w c = u c ∧ (w k).val ≤ (w c).val ∧ (w c).val ≤ (u k).val).image
    fun c ↦ Fin.rev (w c)
  have hMk_card : Mk.card = (Finset.univ.filter fun c : Fin n ↦
      m ≤ c.val ∧ c.val < ik.val ∧ w c = u c ∧
        (w k).val ≤ (w c).val ∧ (w c).val ≤ (u k).val).card :=
    Finset.card_image_of_injective _ (Fin.rev_injective.comp w.injective)
  have hMk_le_W : Mk ⊆ W := fun q hq ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Fin.rev_rev] at hc ⊢; omega
  have hMk_le_Fi : coordSubspace K Mk ≤ F.subspace ik ⊓ coordSubspace K W := by
    rw [coordSubspace_eq_span, Submodule.span_le]; rintro _ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨c, hc, hcq⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hci : c.succ ≤ ik := Fin.le_def.mpr (by simp; omega)
    have ⟨_, hfin_c⟩ := subspace_splits_interval hF c.succ (Nat.le_succ _) (w c).isLt
      (fixed_right_countGE_eq hpieri.1 hc.1 hc.2.2.1 (Or.inr rfl) (Or.inl rfl))
      (fixed_right_countGE_eq hpieri.1 hc.1 hc.2.2.1 (Or.inr rfl) (Or.inr rfl))
    rw [show (Finset.univ.filter fun q : Fin n ↦
          (w c).val ≤ (Fin.rev q).val ∧ (Fin.rev q).val < (w c).val + 1) = {Fin.rev (w c)} from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.rev_injective (by rw [Fin.rev_rev]; exact Fin.ext (by omega)),
          fun h ↦ by subst h; simp⟩,
      show (Finset.univ.filter fun r : Fin n ↦
          r.val < c.succ.val ∧ (w c).val ≤ (w r).val ∧ (w r).val < (w c).val + 1) = {c} from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.val_succ]
        exact ⟨fun h ↦ w.injective (Fin.ext (by omega)), fun h ↦ by subst h; omega⟩,
      Finset.card_singleton] at hfin_c
    have heq_sub : F.subspace c.succ ⊓ coordSubspace K {Fin.rev (w c)} =
        coordSubspace K {Fin.rev (w c)} :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hfin_c, finrank_coordSubspace]; simp)
    have hmem_e : (Pi.single (Fin.rev (w c)) (1 : K) : Fin n → K) ∈
        F.subspace c.succ ⊓ coordSubspace K {Fin.rev (w c)} := by
      rw [heq_sub, mem_coordSubspace_iff]
      intro r hr; exact Pi.single_eq_of_ne (by simpa using hr) 1
    change (Pi.single q (1 : K) : Fin n → K) ∈ F.subspace ik ⊓ coordSubspace K W; rw [← hcq]
    exact ⟨F.mono hci hmem_e.1, mem_coordSubspace_iff.mpr fun r hr ↦ Pi.single_eq_of_ne
      (fun h ↦ hr (by rw [h, hcq]; exact hMk_le_W hq)) 1⟩
  have hpart_i : (Finset.univ.filter fun q : Fin n ↦
      q.val < ik.val ∧ (w k).val ≤ (w q).val ∧ (w q).val < (u k).val + 1).card =
      Desc.card + Mk.card := by
    rw [hMk_card, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ by omega)]
    congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun ⟨hq1, hq2, hq3⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hqm : q.val < m
      · left; refine ⟨hqm, Fin.le_def.mpr hq2, ?_⟩
        by_cases hqk : q = k
        · subst hqk; exact le_rfl
        · exact (pieri_desc_of_lt hpieri hk hqm
            (lt_of_le_of_ne hq2 fun h ↦ hqk (w.injective h.symm)) (Fin.le_def.mpr (by omega))).2
      · right; refine ⟨not_lt.mp hqm, hq1, ?_, hq2, by omega⟩
        by_contra hne
        have hmem_snd : q ∈ steps.map Prod.snd := by
          by_contra hnot
          exact hne ((isKBruhatChain_right_fixed_iff hpieri.1 (not_lt.mp hqm)).mpr hnot)
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hmem_snd
        dsimp only at hq1 hq2 hq3 hqm
        have : m ≤ b.val := not_lt.mp hqm
        obtain ⟨b₀, hb₀, hlb₀, hrb₀⟩ := hs4 k hk (w b)
          (lt_of_le_of_ne hq2 fun h ↦ by have hkb := w.injective h.symm; subst hkb; omega)
          (Fin.le_def.mpr (by omega))
        obtain ⟨b₁, hb₁, hlt_r⟩ := Finset.lt_sup_iff.mp
          (show b.val < rVal by have : ik.val = max m rVal := rfl; omega)
        simp only [ancBs, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hb₁
        obtain ⟨p₁, ⟨hp₁, h1p, h2p⟩, rfl⟩ := hb₁
        have hne_p₁ : p₁.2 ≠ b₀ := fun he ↦ by
          have := (hs1 (k, b₀) hb₀).2.2; subst he; exact (this.trans_lt h2p).ne rfl
        have hlt_p₁ := (hl2 p₁ hp₁ (k, b₀) hb₀ hne_p₁ (Or.inl ⟨h1p.trans_le (hs1 (k, b₀) hb₀).1,
          (hs1 (k, b₀) hb₀).2.1.trans ((hs1 (k, b₀) hb₀).2.2.trans_lt h2p)⟩)).2.1
        have hle_b₀ : b₀.val ≤ b.val := by
          by_cases hbb₀ : b = b₀
          · subst hbb₀; exact le_rfl
          · exact (hl2 (k, b₀) hb₀ (a, b) hab (Ne.symm hbb₀) (Or.inr ⟨hlb₀,
              lt_of_le_of_ne hrb₀ fun h ↦ hbb₀ (w.injective h)⟩)).2.1.le
        have : p₁.2.val < b₀.val := hlt_p₁; omega
    · rcases h with ⟨hqm, hq2, hq3⟩ | ⟨hqm, hq1, _, hq2, hq3⟩
      · exact ⟨lt_of_lt_of_le hqm (le_max_left m rVal), hq2,
          Nat.lt_succ_of_le ((isKBruhatChain_mono_left hpieri.1 q hqm).trans hq3)⟩
      · exact ⟨hq1, hq2, Nat.lt_succ_of_le hq3⟩
  have hFm_no_M : F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ≤ coordSubspace K Mkᶜ := by
    refine (subspace_le_span_of_isKBruhatChain hm hpieri.1 hF).trans ?_
    rw [← coordSubspace_eq_span]; intro v hv; rw [mem_coordSubspace_iff] at hv ⊢
    intro q hq; refine hv q fun hmem ↦ ?_
    rw [Finset.mem_compl, not_not] at hq
    obtain ⟨c₁, hc₁, heq₁⟩ := Finset.mem_image.mp hmem
    obtain ⟨c₂, hc₂, heq₂⟩ := Finset.mem_image.mp hq
    have : c₁ = c₂ := w.injective (Fin.rev_injective (heq₁.trans heq₂.symm)); subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hc₁.elim (fun _ ↦ by omega) (fun h ↦ h.2.ne hc₂.2.2.1.symm)
  have hdisj_kM : (F.subspace k.succ ⊓ coordSubspace K W) ⊓ coordSubspace K Mk = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have h1 := mem_coordSubspace_iff.mp (hFm_no_M (F.mono (Fin.le_def.mpr (by simp; omega)) hv.1.1))
    ext q; by_cases hq : q ∈ Mk
    · exact h1 q (by simpa using hq)
    · exact (mem_coordSubspace_iff.mp hv.2) q hq
  have hle_sup : (F.subspace k.succ ⊓ coordSubspace K W) ⊔ coordSubspace K Mk ≤
      F.subspace ik ⊓ coordSubspace K W :=
    sup_le (inf_le_inf_right _ (F.mono (Fin.le_def.mpr (by
      have : m ≤ ik.val := le_max_left m rVal; simp; omega)))) hMk_le_Fi
  have hsum_i := Submodule.finrank_sup_add_finrank_inf_eq
    (F.subspace k.succ ⊓ coordSubspace K W) (coordSubspace K Mk)
  rw [hdisj_kM, finrank_bot, add_zero, hfin_k, hdesc_eq, finrank_coordSubspace] at hsum_i
  have heq_FiW : (F.subspace k.succ ⊓ coordSubspace K W) ⊔ coordSubspace K Mk =
      F.subspace ik ⊓ coordSubspace K W :=
    Submodule.eq_of_le_of_finrank_eq hle_sup (by rw [hsum_i, hfin_i, hpart_i])
  have hFm_W_eq : F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ⊓ coordSubspace K W =
      F.subspace k.succ ⊓ coordSubspace K W := by
    refine le_antisymm (fun v hv ↦ ?_)
      (inf_le_inf_right _ (F.mono (Fin.le_def.mpr (by simp; omega))))
    have hvi : v ∈ F.subspace ik ⊓ coordSubspace K W :=
      ⟨F.mono (Fin.le_def.mpr (le_max_left m rVal)) hv.1, hv.2⟩
    rw [← heq_FiW] at hvi; obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hvi
    have hv₂0 : v₂ = 0 := by
      ext q; by_cases hq : q ∈ Mk
      · have h0 := (mem_coordSubspace_iff.mp (hFm_no_M hv.1)) q (by simpa using hq)
        have h1 := (mem_coordSubspace_iff.mp
          (hFm_no_M (F.mono (Fin.le_def.mpr (by simp; omega)) hv₁.1))) q (by simpa using hq)
        simp only [Pi.add_apply] at h0; rw [h1, zero_add] at h0; exact h0
      · exact (mem_coordSubspace_iff.mp hv₂) q hq
    simpa [hv₂0] using hv₁
  refine ⟨le_antisymm (sup_le inf_le_left inf_le_left) fun v hv ↦ ?_,
    by rw [hFm_W_eq, hfin_k, hdesc_eq]⟩
  have hvi : v ∈ F.subspace ik := F.mono (Fin.le_def.mpr (le_max_left m rVal)) hv
  rw [← hsplit_i] at hvi; obtain ⟨vW, hvW, vWc, hvWc, rfl⟩ := Submodule.mem_sup.mp hvi
  rw [← heq_FiW] at hvW; obtain ⟨v₁, hv₁, vM, hvM, rfl⟩ := Submodule.mem_sup.mp hvW
  have hvM0 : vM = 0 := by
    ext q; by_cases hq : q ∈ Mk
    · have h0 := (mem_coordSubspace_iff.mp (hFm_no_M hv)) q (by simpa using hq)
      have h1 := (mem_coordSubspace_iff.mp
        (hFm_no_M (F.mono (Fin.le_def.mpr (by simp; omega)) hv₁.1))) q (by simpa using hq)
      have h2 := (mem_coordSubspace_iff.mp hvWc.2) q (by simp [hMk_le_W hq])
      simp only [Pi.add_apply] at h0; rw [h1, h2, zero_add, add_zero] at h0; exact h0
    · exact (mem_coordSubspace_iff.mp hvM) q hq
  rw [hvM0, add_zero]
  have hv₁_m : v₁ ∈ F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ⊓ coordSubspace K W :=
    ⟨F.mono (Fin.le_def.mpr (by simp; omega)) hv₁.1, hv₁.2⟩
  exact Submodule.add_mem_sup hv₁_m ⟨by
    rw [show vWc = (v₁ + vWc) - v₁ by abel]
    exact Submodule.sub_mem _ (by simpa [hvM0] using hv) hv₁_m.1, hvWc.2⟩

/-- **Sottile's Pieri intersection theorem**: for any Pieri $m$-Bruhat chain from $w$
to $u$, any $F_\bullet \in X_w^u$, and any $j < m$, one has $\dim_K(F_m \cap L_j) = 1$. -/
theorem finrank_inf_pieriSupportSubspace_eq_one (hm : m ≤ n) {w u : Equiv.Perm (Fin n)}
    {steps : List (Fin n × Fin n)} (hpieri : IsPieriKBruhatChain m w u steps)
    {F : CompleteFlag K n (Fin n → K)} (hF : F ∈ richardsonVariety K w u)
    {j : Fin n} (hj : j.val < m) :
    Module.finrank K ↥(F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ ⊓
      pieriSupportSubspace K w steps j) = 1 := by
  let Fm := F.subspace ⟨m, Nat.lt_succ_of_le hm⟩
  let W : Fin n → Finset (Fin n) := fun k ↦
    Finset.univ.filter fun q : Fin n ↦ (w k).val ≤ (Fin.rev q).val ∧ (Fin.rev q).val ≤ (u k).val
  let Desc : Fin n → Finset (Fin n) := fun k ↦
    Finset.univ.filter fun c : Fin n ↦ c.val < m ∧ w k ≤ w c ∧ u c ≤ u k
  have ⟨hs1, _, _, hs4⟩ := pieri_step_vals hpieri
  have ⟨_, hl2⟩ := pieri_laminar hpieri
  have hlam : ∀ {c₁ c₂ : Fin n}, c₁.val < m → c₂.val < m → c₁ ≠ c₂ →
      Disjoint (W c₁) (W c₂) ∨ W c₁ ⊆ W c₂ ∨ W c₂ ⊆ W c₁ := by
    intro c₁ c₂ hc₁ hc₂ hne
    by_cases hd : Disjoint (W c₁) (W c₂)
    · exact Or.inl hd
    · obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.mp hd
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      rcases lt_or_gt_of_ne (w.injective.ne hne) with hlt | hlt
      · right; right
        have hu₂ := (pieri_desc_of_lt hpieri hc₁ hc₂ hlt (Fin.le_def.mpr (by omega))).2
        intro r hr; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have : (w c₁).val < (w c₂).val := hlt; have : (u c₂).val ≤ (u c₁).val := hu₂; omega
      · right; left
        have hu₁ := (pieri_desc_of_lt hpieri hc₂ hc₁ hlt (Fin.le_def.mpr (by omega))).2
        intro r hr; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have : (w c₂).val < (w c₁).val := hlt; have : (u c₁).val ≤ (u c₂).val := hu₁; omega
  let Dstrict : Finset (Fin n) := (Desc j).erase j
  let Kj : Finset (Fin n) := Dstrict.filter fun c ↦
    ∀ d ∈ Dstrict, d ≠ c → ¬ (w d ≤ w c ∧ u c ≤ u d)
  have hKj_sub : ∀ c ∈ Kj, c.val < m ∧ c ≠ j ∧ w j ≤ w c ∧ u c ≤ u j := fun c hc ↦ by
    simp only [Kj, Dstrict, Finset.mem_filter, Finset.mem_erase, Desc,
      Finset.mem_univ, true_and] at hc
    exact ⟨hc.1.2.1, hc.1.1, hc.1.2.2.1, hc.1.2.2.2⟩
  have hsub_bounds : ∀ {c₁ c₂ : Fin n}, c₁.val < m → W c₁ ⊆ W c₂ → w c₂ ≤ w c₁ ∧ u c₁ ≤ u c₂ := by
    intro c₁ c₂ hc₁ hsub
    have hwu₁ : (w c₁).val ≤ (u c₁).val := isKBruhatChain_mono_left hpieri.1 c₁ hc₁
    have hw1 : Fin.rev (w c₁) ∈ W c₂ := hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Fin.rev_rev]; exact ⟨le_rfl, hwu₁⟩⟩)
    have hu1 : Fin.rev (u c₁) ∈ W c₂ := hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Fin.rev_rev]; exact ⟨hwu₁, le_rfl⟩⟩)
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev] at hw1 hu1
    exact ⟨hw1.1, hu1.2⟩
  have hKj_disj : ∀ c₁ ∈ Kj, ∀ c₂ ∈ Kj, c₁ ≠ c₂ → Disjoint (W c₁) (W c₂) :=
    fun c₁ h1 c₂ h2 hne ↦ by
      rcases hlam (hKj_sub c₁ h1).1 (hKj_sub c₂ h2).1 hne with hd | hsub | hsub
      · exact hd
      · exact False.elim ((Finset.mem_filter.mp h1).2 c₂ (Finset.mem_filter.mp h2).1 hne.symm
          (hsub_bounds (hKj_sub c₁ h1).1 hsub))
      · exact False.elim ((Finset.mem_filter.mp h2).2 c₁ (Finset.mem_filter.mp h1).1 hne
          (hsub_bounds (hKj_sub c₂ h2).1 hsub))
  have hcover_D : ∀ d ∈ Dstrict, ∃ c ∈ Kj, w c ≤ w d ∧ u d ≤ u c := fun d hd ↦ by
    let AncD : Finset (Fin n) := Dstrict.filter fun c ↦ w c ≤ w d ∧ u d ≤ u c
    obtain ⟨c, hc, hmax⟩ := AncD.exists_max_image (fun c ↦ (u c).val - (w c).val)
      ⟨d, Finset.mem_filter.mpr ⟨hd, le_rfl, le_rfl⟩⟩
    have hc' := Finset.mem_filter.mp hc
    refine ⟨c, Finset.mem_filter.mpr ⟨hc'.1, fun e he hne_ec ⟨h1, h2⟩ ↦ ?_⟩, hc'.2⟩
    have hle_len := hmax e (Finset.mem_filter.mpr ⟨he, h1.trans hc'.2.1, hc'.2.2.trans h2⟩)
    have : (w e).val < (w c).val := lt_of_le_of_ne h1 fun h ↦ hne_ec (w.injective (Fin.ext h))
    have : (w c).val ≤ (u c).val := isKBruhatChain_mono_left hpieri.1 c
      (Finset.mem_filter.mp (Finset.mem_erase.mp hc'.1).2).2.1
    have : (u c).val ≤ (u e).val := h2; omega
  have hDesc_card : (Desc j).card = 1 + ∑ c ∈ Kj, (Desc c).card := by
    have hj_mem : j ∈ Desc j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, le_rfl, le_rfl⟩
    rw [← Finset.card_erase_add_one hj_mem, add_comm]; congr 1
    rw [show (Desc j).erase j = Kj.biUnion Desc from by
      ext d; simp only [Finset.mem_biUnion, Desc, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hd ↦ ?_, fun ⟨c, hc, hdm, h1, h2⟩ ↦ ?_⟩
      · obtain ⟨c, hc, h1, h2⟩ := hcover_D d hd
        exact ⟨c, hc, (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2.1, h1, h2⟩
      · have hc' := hKj_sub c hc
        exact Finset.mem_erase.mpr ⟨fun hdj ↦ hc'.2.1
          (w.injective (le_antisymm (hdj ▸ h1) hc'.2.2.1)), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hdm, hc'.2.2.1.trans h1, h2.trans hc'.2.2.2⟩⟩,
      Finset.card_biUnion]
    intro c₁ h1 c₂ h2 hne; change Disjoint (Desc c₁) (Desc c₂)
    rw [Finset.disjoint_left]; intro d hd1 hd2
    simp only [Desc, Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
    exact (Finset.disjoint_left.mp (hKj_disj c₁ h1 c₂ h2 hne)) (a := Fin.rev (w d))
      (by simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
          exact ⟨hd1.2.1, (isKBruhatChain_mono_left hpieri.1 d hd1.1).trans hd1.2.2⟩)
      (by simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
          exact ⟨hd2.2.1, (isKBruhatChain_mono_left hpieri.1 d hd2.1).trans hd2.2.2⟩)
  have hLj_sub_W : pieriSupportSet w steps j ⊆ W j := fun q hq ↦ by
    simp only [pieriSupportSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq, W, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with rfl | ⟨p, ⟨hp, rfl⟩, rfl⟩
    · simp [isKBruhatChain_mono_left hpieri.1 j hj]
    · have := hs1 p hp; simp only [Fin.rev_rev]; exact ⟨this.1.trans this.2.1.le, this.2.2⟩
  have hLj_disj_Kj : ∀ c ∈ Kj, Disjoint (pieriSupportSet w steps j) (W c) := fun c hc ↦ by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [pieriSupportSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at hq1
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hq2
    have hc' := hKj_sub c hc
    rcases hq1 with rfl | ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩
    · simp only [Fin.rev_rev] at hq2; exact hc'.2.1 (w.injective (le_antisymm hq2.1 hc'.2.2.1))
    · simp only [Fin.rev_rev] at hq2
      obtain ⟨b₂, hb₂, hlb₂, hrb₂⟩ := hs4 c hc'.1 (w b) (lt_of_le_of_ne hq2.1 fun h ↦ by
        have hcb : c = b := w.injective h
        have hbm : m ≤ b.val := (isKBruhatChain_mem_steps_bounds hpieri.1 hab).2
        have hcm : c.val < m := hc'.1
        subst hcb; omega) hq2.2
      have hne_b : b₂ ≠ b := fun h ↦ hc'.2.1 (pieri_eq_fst_of_eq_snd hpieri (h ▸ hb₂) hab)
      have hlt_jc := (hl2 (c, b₂) hb₂ (a, b) hab hne_b
        (Or.inr ⟨hlb₂, lt_of_le_of_ne hrb₂ fun h ↦ hne_b (w.injective h.symm)⟩)).1
      have hlt_cj := (pieri_desc_of_lt hpieri hj hc'.1
        (lt_of_le_of_ne hc'.2.2.1 fun h ↦ hc'.2.1 (w.injective h.symm))
        ((isKBruhatChain_mono_left hpieri.1 c hc'.1).trans hc'.2.2.2)).1
      exact (hlt_jc.trans hlt_cj).false
  have hW_cover : ∀ q ∈ W j, q ∈ pieriSupportSet w steps j ∨ q ∈ pieriComplementSet m w u ∨
      ∃ c ∈ Kj, q ∈ W c := by
    intro q hq; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let k : Fin n := w⁻¹ (Fin.rev q); have hqk : Fin.rev (w k) = q := by simp [k]
    rw [← hqk, Fin.rev_rev] at hq
    by_cases hkm : k.val < m
    · by_cases hkj : k = j
      · subst hkj; left; rw [← hqk]; exact Finset.mem_insert_self _ _
      · right; right
        have huk := (pieri_desc_of_lt hpieri hj hkm
          (lt_of_le_of_ne hq.1 fun h ↦ hkj (w.injective h.symm)) (Fin.le_def.mpr hq.2)).2
        obtain ⟨c, hc, h1, h2⟩ := hcover_D k (Finset.mem_erase.mpr
          ⟨hkj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm, hq.1, huk⟩⟩)
        exact ⟨c, hc, by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, ← hqk, Fin.rev_rev]
          exact ⟨h1, (isKBruhatChain_mono_left hpieri.1 k hkm).trans h2⟩⟩
    · have hmk : m ≤ k.val := not_lt.mp hkm
      by_cases hfix : w k = u k
      · exact Or.inr (Or.inl (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk, hfix⟩, hqk⟩))
      · have hmem_snd : k ∈ steps.map Prod.snd := by
          by_contra hnot; exact hfix ((isKBruhatChain_right_fixed_iff hpieri.1 hmk).mpr hnot)
        obtain ⟨⟨a, b⟩, hab, hkb⟩ := List.mem_map.mp hmem_snd
        dsimp only at hkb; rw [← hkb] at hq hqk hmk
        by_cases haj : a = j
        · subst haj; left; rw [← hqk]
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨hab, by simp⟩, rfl⟩))
        · right; right
          obtain ⟨b₀, hb₀, hlb₀, hrb₀⟩ := hs4 j hj (w b) (lt_of_le_of_ne hq.1 fun h ↦ by
            have hjb := w.injective h.symm; subst hjb; omega) (Fin.le_def.mpr hq.2)
          have hne_b : b₀ ≠ b := fun h ↦ haj (pieri_eq_fst_of_eq_snd hpieri hab (h ▸ hb₀))
          have hlt2 := hl2 (j, b₀) hb₀ (a, b) hab hne_b
            (Or.inr ⟨hlb₀, lt_of_le_of_ne hrb₀ fun h ↦ hne_b (w.injective h.symm)⟩)
          have ham := (isKBruhatChain_mem_steps_bounds hpieri.1 hab).1
          have hwa_gt : w j < w a := not_le.mp fun hle ↦
            (hlt2.1.trans (pieri_desc_of_lt hpieri ham hj
              (lt_of_le_of_ne hle fun h ↦ haj (w.injective h))
              ((hs1 (j, b₀) hb₀).1.trans (hlt2.2.2.1.le.trans
                ((hs1 (a, b) hab).2.1.le.trans (hs1 (a, b) hab).2.2)))).1).false
          have hua_le : u a ≤ u j := not_lt.mp fun hgt ↦ by
            obtain ⟨b₁, hb₁, hlb₁, hrb₁⟩ := hs4 a ham (w b₀)
              (((hs1 (a, b) hab).1.trans (hs1 (a, b) hab).2.1.le).trans_lt hlt2.2.2.2)
              ((hs1 (j, b₀) hb₀).2.2.trans hgt.le)
            have hne_10 : b₁ ≠ b₀ := fun h ↦ haj (pieri_eq_fst_of_eq_snd hpieri (h ▸ hb₁) hb₀)
            exact (hlt2.1.trans (hl2 (a, b₁) hb₁ (j, b₀) hb₀ hne_10
              (Or.inr ⟨hlb₁, lt_of_le_of_ne hrb₁ fun h ↦ hne_10 (w.injective h.symm)⟩)).1).false
          obtain ⟨c, hc, h1, h2⟩ := hcover_D a (Finset.mem_erase.mpr
            ⟨haj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ham, hwa_gt.le, hua_le⟩⟩)
          exact ⟨c, hc, by
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, ← hqk, Fin.rev_rev]
            exact ⟨h1.trans ((hs1 (a, b) hab).1.trans (hs1 (a, b) hab).2.1.le),
              (hs1 (a, b) hab).2.2.trans h2⟩⟩
  have hFm_no_M : Fm ≤ coordSubspace K (pieriComplementSet m w u)ᶜ := by
    refine (subspace_le_span_of_isKBruhatChain hm hpieri.1 hF).trans ?_
    rw [← coordSubspace_eq_span]; intro v hv; rw [mem_coordSubspace_iff] at hv ⊢
    intro q hq; refine hv q fun hmem ↦ ?_
    rw [Finset.mem_compl, not_not] at hq
    obtain ⟨c₁, hc₁, heq₁⟩ := Finset.mem_image.mp hmem
    obtain ⟨c₂, hc₂, heq₂⟩ := Finset.mem_image.mp hq
    have : c₁ = c₂ := w.injective (Fin.rev_injective (heq₁.trans heq₂.symm)); subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hc₁.elim (fun _ ↦ by omega) (fun h ↦ h.2.ne hc₂.2.symm)
  have hsplit_sub : ∀ T : Finset (Fin n), T ⊆ Kj →
      (Fm ⊓ coordSubspace K (W j \ T.biUnion W)) ⊔
        (⨆ c ∈ T, Fm ⊓ coordSubspace K (W c)) = Fm ⊓ coordSubspace K (W j) ∧
      Module.finrank K ↥(Fm ⊓ coordSubspace K (W j)) =
        Module.finrank K ↥(Fm ⊓ coordSubspace K (W j \ T.biUnion W)) +
        ∑ c ∈ T, (Desc c).card := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.biUnion_empty, show W j \ ∅ = W j by ext; simp]; simp
    | @insert c T hcT ih =>
      intro hsub
      have hcK : c ∈ Kj := hsub (Finset.mem_insert_self c T)
      have hT_sub : T ⊆ Kj := (Finset.subset_insert c T).trans hsub
      obtain ⟨ih_sup, ih_dim⟩ := ih hT_sub
      have ⟨hsp_c, hdim_c⟩ := subspace_splits_pieri_interval hpieri hm hF (hKj_sub c hcK).1
      change (Fm ⊓ coordSubspace K (W c)) ⊔ (Fm ⊓ coordSubspace K (W c)ᶜ) = Fm at hsp_c
      change Module.finrank K ↥(Fm ⊓ coordSubspace K (W c)) = (Desc c).card at hdim_c
      have hWc_sub : W c ⊆ W j \ T.biUnion W := fun q hq ↦ Finset.mem_sdiff.mpr
        ⟨by simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            have hc' := hKj_sub c hcK
            have : (w j).val ≤ (w c).val := hc'.2.2.1
            have : (u c).val ≤ (u j).val := hc'.2.2.2; omega,
         fun hmem ↦ by
            obtain ⟨d, hdT, hqd⟩ := Finset.mem_biUnion.mp hmem
            exact Finset.disjoint_left.mp
              (hKj_disj c hcK d (hT_sub hdT) fun h ↦ hcT (h ▸ hdT)) hq hqd⟩
      have hS_split : (Fm ⊓ coordSubspace K (W j \ (insert c T).biUnion W)) ⊔
          (Fm ⊓ coordSubspace K (W c)) = Fm ⊓ coordSubspace K (W j \ T.biUnion W) := by
        refine le_antisymm (sup_le (inf_le_inf_left _ (coordSubspace_mono
            (Finset.sdiff_subset_sdiff Finset.Subset.rfl
              (Finset.biUnion_subset_biUnion_of_subset_left W (Finset.subset_insert c T)))))
          (inf_le_inf_left _ (coordSubspace_mono hWc_sub))) fun v hv ↦ ?_
        have hvm : v ∈ Fm := hv.1; rw [← hsp_c] at hvm
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hvm
        rw [add_comm]
        refine Submodule.add_mem_sup ⟨hv₂.1, mem_coordSubspace_iff.mpr fun q hq ↦ ?_⟩ hv₁
        by_cases hqc : q ∈ W c
        · exact (mem_coordSubspace_iff.mp hv₂.2) q (by simpa using hqc)
        · have h0 : (v₁ + v₂) q = 0 := (mem_coordSubspace_iff.mp hv.2) q fun hmem ↦ hq (by
            rw [Finset.biUnion_insert, Finset.mem_sdiff, Finset.mem_union]
            exact ⟨(Finset.mem_sdiff.mp hmem).1, not_or.mpr ⟨hqc, (Finset.mem_sdiff.mp hmem).2⟩⟩)
          have h1 : v₁ q = 0 := (mem_coordSubspace_iff.mp hv₁.2) q hqc
          simp only [Pi.add_apply] at h0; rw [h1, zero_add] at h0; exact h0
      have hdisj_step : (Fm ⊓ coordSubspace K (W j \ (insert c T).biUnion W)) ⊓
          (Fm ⊓ coordSubspace K (W c)) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v hv; ext q
        by_cases hqc : q ∈ W c
        · exact (mem_coordSubspace_iff.mp hv.1.2) q (by simp [hqc])
        · exact (mem_coordSubspace_iff.mp hv.2.2) q hqc
      have hsum_step := Submodule.finrank_sup_add_finrank_inf_eq
        (Fm ⊓ coordSubspace K (W j \ (insert c T).biUnion W)) (Fm ⊓ coordSubspace K (W c))
      rw [hS_split, hdisj_step, finrank_bot, add_zero, hdim_c] at hsum_step
      refine ⟨?_, by rw [ih_dim, hsum_step, Finset.sum_insert hcT]; omega⟩
      rw [Finset.iSup_insert, ← sup_assoc, hS_split, ih_sup]
  have ⟨_, hdim_total⟩ := hsplit_sub Kj Finset.Subset.rfl
  have hdim_Wj := (subspace_splits_pieri_interval hpieri hm hF hj).2
  have heq_rem : Fm ⊓ coordSubspace K (W j \ Kj.biUnion W) =
      Fm ⊓ pieriSupportSubspace K w steps j := by
    rw [pieriSupportSubspace_def, ← coordSubspace_eq_span]
    ext v; simp only [Submodule.mem_inf, mem_coordSubspace_iff]
    refine ⟨fun ⟨hvF, hvS⟩ ↦ ⟨hvF, fun q hq ↦ ?_⟩, fun ⟨hvF, hvL⟩ ↦ ⟨hvF, fun q hq ↦ ?_⟩⟩
    · by_cases hqW : q ∈ W j
      · rcases hW_cover q hqW with hL | hM | ⟨c, hc, hqc⟩
        · exact absurd hL hq
        · exact (mem_coordSubspace_iff.mp (hFm_no_M hvF)) q (by simpa using hM)
        · exact hvS q fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨c, hc, hqc⟩)
      · exact hvS q (by simp [hqW])
    · refine hvL q fun hqL ↦ hq (Finset.mem_sdiff.mpr ⟨hLj_sub_W hqL, fun hmem ↦ ?_⟩)
      obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.disjoint_left.mp (hLj_disj_Kj c hc) hqL hqc
  rw [← heq_rem]; change Module.finrank K ↥(Fm ⊓ coordSubspace K (W j)) = _ at hdim_Wj
  rw [hdim_Wj, hDesc_card] at hdim_total; omega

end SottileDecomposition

/-! ### Concrete nontrivial witnesses on $\mathbb{Q}^3$ -/

section Witnesses

/-- Concrete positive and negative witnesses for `IsKBruhatStep`, `IsPieriKBruhatChain`, and
`finrank_inf_pieriSupportSubspace_eq_one` on $\mathbb{Q}^3$. -/
theorem pieriKBruhatChain_fin_three_witness :
    IsPieriKBruhatChain 1 (1 : Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) [(0, 1)] ∧
    ¬ IsKBruhatStep 1 (Equiv.swap (0 : Fin 3) 1) (1 : Equiv.Perm (Fin 3)) 0 1 ∧
    Module.finrank ℚ ↥((coordFlag ℚ (1 : Equiv.Perm (Fin 3))).subspace 1 ⊓
      pieriSupportSubspace ℚ (1 : Equiv.Perm (Fin 3)) [(0, 1)] 0) = 1 := by
  have hstep : IsKBruhatStep 1 (1 : Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) 0 1 :=
    ⟨by omega, by omega, by simp, by decide, fun q h0 h1 ↦ by fin_cases q <;> omega⟩
  have hpieri :
      IsPieriKBruhatChain 1 (1 : Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) [(0, 1)] :=
    ⟨IsKBruhatChain.cons hstep (IsKBruhatChain.nil _), by simp⟩
  refine ⟨hpieri, fun h ↦ by have := h.2.2.2.1; revert this; decide, ?_⟩
  have hF : coordFlag ℚ (1 : Equiv.Perm (Fin 3)) ∈
      richardsonVariety ℚ (1 : Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) :=
    coordFlag_mem_richardsonVariety_iff.mpr ⟨(permCoxeterSystem 3).bruhatLE_refl 1,
      (kBruhatLE_iff_exists_isKBruhatChain.mpr ⟨[(0, 1)], hpieri.1⟩).bruhatLE⟩
  exact finrank_inf_pieriSupportSubspace_eq_one (n := 3) (m := 1) (by omega) hpieri hF (by omega)

end Witnesses

end Module.CompleteFlag
