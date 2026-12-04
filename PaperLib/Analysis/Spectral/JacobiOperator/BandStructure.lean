module

public import PaperLib.Analysis.Spectral.JacobiOperator.BlochMatrix
public import PaperLib.Analysis.Spectral.JacobiOperator.SplitPolynomial
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Floquet Band Decomposition for Split Real Polynomials and Trace Polynomials

Floquet spectral band decomposition of `{x : ℝ | |P.eval x| ≤ 2}` into `P.natDegree` ordered
spectral bands `[α k, β k]` for real split polynomials, branch localization for monotone/antitone
intervals, and specializations to Chebyshev polynomials and discrete Schrödinger trace polynomials
`JacobiOperator.tracePoly`.

## Main declarations

- `JacobiOperator.exists_bands_of_splits`,
  `JacobiOperator.exists_isBand_superset_of_monotoneOn_or_antitoneOn`,
  `JacobiOperator.isBand_of_monotoneOn_or_antitoneOn_of_abs_eval_eq_two`.
- `JacobiOperator.isBand_two_mul_chebyshev_T_two_left`,
  `JacobiOperator.isBand_two_mul_chebyshev_T_two_right`,
  `JacobiOperator.isBand_X_sq_sub_two_left`, `JacobiOperator.isBand_X_sq_sub_two_right`,
  `JacobiOperator.exists_bands_tracePoly`.
-/

public section

noncomputable section

namespace JacobiOperator

private lemma exists_abs_eval_gt_two_left_and_right {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : P.Splits) (t : ℝ) : (∃ L < t, 2 < |P.eval L|) ∧ (∃ R > t, 2 < |P.eval R|) := by
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hq
  have hlc : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let B : ℝ := max (2 / |P.leadingCoeff| + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB2 : 2 / |P.leadingCoeff| < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let S_abs : ℝ := (P.roots.map abs).sum
  have hS_ge : ∀ r ∈ P.roots, |r| ≤ S_abs := fun r hr ↦ Multiset.single_le_sum (fun x hx ↦ by
    obtain ⟨r', _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg r')
    _ (Multiset.mem_map_of_mem abs hr)
  have hcard : 1 ≤ P.roots.card := by rw [← hsplit.natDegree_eq_card_roots]; exact hq
  have hpow : 2 < |P.leadingCoeff| * B ^ P.roots.card := by
    have h2 : 2 < |P.leadingCoeff| * B := by rw [mul_comm]; exact (div_lt_iff₀ hlc).mp hB2
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (le_self_pow₀ hB1 (by omega)) hlc.le)
  refine ⟨⟨min t (-S_abs - B) - 1, by linarith [min_le_left t (-S_abs - B)], ?_⟩,
      ⟨max t (S_abs + B) + 1, by linarith [le_max_left t (S_abs + B)], ?_⟩⟩
  · refine lt_of_lt_of_le hpow (abs_eval_ge_of_splits hsplit (by linarith) fun r hr ↦ ?_)
    have hL : min t (-S_abs - B) - 1 ≤ -S_abs - B - 1 := by linarith [min_le_right t (-S_abs - B)]
    rw [abs_sub_comm (min t (-S_abs - B) - 1) r]
    exact le_trans (by linarith [hS_ge r hr, neg_abs_le r]) (le_abs_self _)
  · refine lt_of_lt_of_le hpow (abs_eval_ge_of_splits hsplit (by linarith) fun r hr ↦ ?_)
    have hR : S_abs + B + 1 ≤ max t (S_abs + B) + 1 := by linarith [le_max_right t (S_abs + B)]
    exact le_trans (by linarith [hS_ge r hr, le_abs_self r]) (le_abs_self _)

private lemma card_image_endpoints_eq {q : ℕ} (E_bands : Finset ℝ) (f : Fin q → ℝ)
    (hf_inj : Function.Injective f) (hf_sub : Finset.univ.image f ⊆ E_bands) :
    ∑ p ∈ E_bands, (if ∃ k, f k = p then (1 : ℕ) else 0) = q := by
  classical
  rw [← Finset.sum_filter]
  have hflt : E_bands.filter (fun p ↦ ∃ k, f k = p) = Finset.univ.image f := by
    ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun ⟨k, hk⟩ ↦
      ⟨hf_sub (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩), k, hk⟩⟩
  rw [hflt, Finset.sum_const, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

private lemma image_Icc_eq_neg_two_two {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hmono : StrictMonoOn P.eval (Set.Icc a b) ∨ StrictAntiOn P.eval (Set.Icc a b))
    (ha2 : |P.eval a| = 2) (hb2 : |P.eval b| = 2) :
    P.eval '' Set.Icc a b = Set.Icc (-2) 2 := by
  have hne : P.eval a ≠ P.eval b := fun heq ↦ by
    rcases hmono with hm | ha
    · exact (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).ne heq
    · exact (ha ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).ne' heq
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp ha2 with hαp | hαn <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hb2 with hβp | hβn
  · exact absurd (hαp.trans hβp.symm) hne
  · refine subset_antisymm ?_ (by
      have hivt := intermediate_value_Icc' hab.le P.continuousOn
      rw [hαp, hβn] at hivt; exact hivt)
    rintro _ ⟨x, hx, rfl⟩
    rcases hmono with hm | ha
    · exfalso; linarith [hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab]
    · exact ⟨hβn ▸ (ha.antitoneOn hx ⟨hab.le, le_rfl⟩ hx.2),
        hαp ▸ (ha.antitoneOn ⟨le_rfl, hab.le⟩ hx hx.1)⟩
  · refine subset_antisymm ?_ (by
      have hivt := intermediate_value_Icc hab.le P.continuousOn
      rw [hαn, hβp] at hivt; exact hivt)
    rintro _ ⟨x, hx, rfl⟩
    rcases hmono with hm | ha
    · exact ⟨hαn ▸ (hm.monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1),
        hβp ▸ (hm.monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2)⟩
    · exfalso; linarith [ha ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab]
  · exact absurd (hαn.trans hβn.symm) hne

private lemma mem_bands_of_abs_eq_two {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    {α β : Fin P.natDegree → ℝ} (hαβ : ∀ k, α k < β k)
    (hord : ∀ k₁ k₂, k₁ < k₂ → β k₁ ≤ α k₂)
    (hIoo_lt : ∀ k, ∀ x ∈ Set.Ioo (α k) (β k), |P.eval x| < 2)
    (hα2 : ∀ k, |P.eval (α k)| = 2) (hβ2 : ∀ k, |P.eval (β k)| = 2)
    {x : ℝ} (hx2 : |P.eval x| = 2) : x ∈ ⋃ k, Set.Icc (α k) (β k) := by
  classical
  let Ppos : Polynomial ℝ := P - Polynomial.C 2
  let Pneg : Polynomial ℝ := P + Polynomial.C 2
  have hPpos_deg : 1 ≤ Ppos.natDegree := by dsimp [Ppos]; rw [Polynomial.natDegree_sub_C]; exact hq
  have hPneg_deg : 1 ≤ Pneg.natDegree := by dsimp [Pneg]; rw [Polynomial.natDegree_add_C]; exact hq
  have hPpos_ne : Ppos ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hPpos_deg
  have hPneg_ne : Pneg ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hPneg_deg
  let Q : Polynomial ℝ := Ppos * Pneg
  have hQ_ne : Q ≠ 0 := mul_ne_zero hPpos_ne hPneg_ne
  have hQ_deg : Q.natDegree = 2 * P.natDegree := by
    rw [Polynomial.natDegree_mul hPpos_ne hPneg_ne, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_add_C]; ring
  have hQ_root_of_2 : ∀ p : ℝ, |P.eval p| = 2 → 1 ≤ Q.rootMultiplicity p := fun p hp ↦ by
    refine (Polynomial.rootMultiplicity_pos hQ_ne).mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hp with h2 | hm2
    · simp [Ppos, h2]
    · simp [Pneg, hm2]
  let E_bands : Finset ℝ := Finset.univ.image α ∪ Finset.univ.image β
  have hα_inj : Function.Injective α := fun k₁ k₂ h ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
    · linarith [hαβ k₁, hord k₁ k₂ h12]
    · linarith [hαβ k₂, hord k₂ k₁ h21]
  have hβ_inj : Function.Injective β := fun k₁ k₂ h ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
    · linarith [hαβ k₂, hord k₁ k₂ h12]
    · linarith [hαβ k₁, hord k₂ k₁ h21]
  have hE_abs : ∀ p ∈ E_bands, |P.eval p| = 2 := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpα | hpβ
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpα; exact hα2 k
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpβ; exact hβ2 k
  have hp_ext : ∀ {p k₁ k₂}, k₁ < k₂ → α k₂ = p → β k₁ = p → P.derivative.eval p = 0 := by
    intro p k₁ k₂ _ rfl hβ
    have hlt_both : ∀ y ∈ Set.Ioo (α k₁) (β k₂), y ≠ α k₂ → |P.eval y| < 2 := fun y hy hne ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ hIoo_lt k₁ y ⟨hy.1, hβ ▸ h⟩)
        (fun h ↦ hIoo_lt k₂ y ⟨h, hy.2⟩)
    have hnhds := Ioo_mem_nhds (hβ ▸ hαβ k₁) (hαβ k₂)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp (hα2 k₂) with hp2 | hn2
    · have hmax : IsLocalMax P.eval (α k₂) := Filter.Eventually.mono hnhds fun y hy ↦ by
        by_cases heq : y = α k₂; · rw [heq]
        · exact (abs_lt.mp (hlt_both y hy heq)).2.le.trans hp2.ge
      simpa [P.deriv] using hmax.deriv_eq_zero
    · have hmin : IsLocalMin P.eval (α k₂) := Filter.Eventually.mono hnhds fun y hy ↦ by
        by_cases heq : y = α k₂; · rw [heq]
        · exact hn2.le.trans (abs_lt.mp (hlt_both y hy heq)).1.le
      simpa [P.deriv] using hmin.deriv_eq_zero
  have hQ_mult_ge : ∀ p ∈ E_bands,
      (if ∃ k, α k = p then 1 else 0) + (if ∃ k, β k = p then 1 else 0) ≤ Q.rootMultiplicity p :=
    fun p hp ↦ by
    by_cases hpa : ∃ k, α k = p <;> by_cases hpb : ∃ k, β k = p
    · obtain ⟨k₂, rfl⟩ := hpa; obtain ⟨k₁, hk₁⟩ := hpb
      have hk12 : k₁ < k₂ := by
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with hk_eq | h21
        · exact (hαβ k₁).ne' (hk₁.trans (congrArg α hk_eq))
        · linarith [hord k₂ k₁ h21, hαβ k₁, hαβ k₂]
      have hp0 := hp_ext hk12 rfl hk₁
      have hite1 : (if ∃ k, α k = α k₂ then (1 : ℕ) else 0) = 1 := by simp
      have hite2 : (if ∃ k, β k = α k₂ then (1 : ℕ) else 0) = 1 := by
        have h_ex : ∃ k, β k = α k₂ := ⟨k₁, hk₁⟩; simp [h_ex]
      rw [hite1, hite2, Polynomial.rootMultiplicity_mul hQ_ne]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp (hα2 k₂) with hpos2 | hneg2
      · have hpP : Ppos.eval (α k₂) = 0 := by simp [Ppos]; linarith
        have hm := two_le_rootMultiplicity_of_deriv_eq_zero hPpos_ne hpP
          (by simpa [Ppos] using hp0); omega
      · have hpP : Pneg.eval (α k₂) = 0 := by simp [Pneg]; linarith
        have hm := two_le_rootMultiplicity_of_deriv_eq_zero hPneg_ne hpP
          (by simpa [Pneg] using hp0); omega
    · simp only [hpa, hpb, ↓reduceIte, add_zero]; exact hQ_root_of_2 p (hE_abs p hp)
    · simp only [hpa, hpb, ↓reduceIte, zero_add]; exact hQ_root_of_2 p (hE_abs p hp)
    · simp [hpa, hpb]
  have hsum_eq : ∑ p ∈ E_bands,
      ((if ∃ k, α k = p then (1 : ℕ) else 0) + (if ∃ k, β k = p then 1 else 0)) =
      2 * P.natDegree := by
    rw [Finset.sum_add_distrib, card_image_endpoints_eq E_bands α hα_inj Finset.subset_union_left,
      card_image_endpoints_eq E_bands β hβ_inj Finset.subset_union_right]; ring
  have hx_in : x ∈ E_bands := by
    by_contra hx_not
    have hsub_Q : insert x E_bands ⊆ Q.roots.toFinset := fun p hp ↦ by
      have hp2 : |P.eval p| = 2 := (Finset.mem_insert.mp hp).elim (· ▸ hx2) (hE_abs p)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr
        ((Polynomial.rootMultiplicity_pos hQ_ne).mp (by have := hQ_root_of_2 p hp2; omega)))
    have hle_roots : (∑ p ∈ insert x E_bands, Q.rootMultiplicity p) ≤ Q.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq Q.roots]; simp_rw [Polynomial.count_roots]
      exact Finset.sum_le_sum_of_subset hsub_Q
    have hlt_2q : 2 * P.natDegree < ∑ p ∈ insert x E_bands, Q.rootMultiplicity p := by
      rw [Finset.sum_insert hx_not]
      have h1 := hQ_root_of_2 x hx2
      have hsum_ge : 2 * P.natDegree ≤ ∑ p ∈ E_bands, Q.rootMultiplicity p :=
        hsum_eq ▸ Finset.sum_le_sum hQ_mult_ge
      omega
    have hcard_le : Q.roots.card ≤ 2 * P.natDegree := hQ_deg ▸ Polynomial.card_roots' Q; omega
  rcases Finset.mem_union.mp hx_in with hxα | hxβ
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxα
    exact Set.mem_iUnion.mpr ⟨k, ⟨le_rfl, (hαβ k).le⟩⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxβ
    exact Set.mem_iUnion.mpr ⟨k, ⟨(hαβ k).le, le_rfl⟩⟩

/-- **Floquet Band Decomposition.** Let $P \in \mathbb{R}[X]$ have degree $q \ge 1$ and satisfy
$(P - c).\mathrm{Splits}$ for every $c \in [-2, 2]$. Then $\{x \in \mathbb{R} \mid |P(x)| \le 2\}$
is the ordered union of $q$ closed bands $[\alpha_k, \beta_k]$ ($\alpha_k < \beta_k$,
$\beta_{k_1} \le \alpha_{k_2}$ for $k_1 < k_2$), each band has a unique root $t_0(k) \in
(\alpha_k, \beta_k)$ of $P$, and $P'(x) \ne 0$ for every $x \in (\alpha_k, \beta_k)$. -/
theorem exists_bands_of_splits {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits) :
    ∃ (α β t₀ : Fin P.natDegree → ℝ),
      (∀ k, α k < β k) ∧
      (∀ k₁ k₂, k₁ < k₂ → β k₁ ≤ α k₂) ∧
      {x : ℝ | |P.eval x| ≤ 2} = ⋃ k, Set.Icc (α k) (β k) ∧
      (∀ k, IsBand P (Set.Icc (α k) (β k))) ∧
      (∀ k, t₀ k ∈ Set.Ioo (α k) (β k) ∧ P.eval (t₀ k) = 0 ∧
        ∀ t ∈ Set.Icc (α k) (β k), P.eval t = 0 → t = t₀ k) ∧
      (∀ k, ∀ x ∈ Set.Ioo (α k) (β k), P.derivative.eval x ≠ 0) := by
  classical
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hq
  have hP_split : P.Splits := by simpa using hsplit 0 (by norm_num)
  have hP_nodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r; by_cases hr : r ∈ P.roots
    · have hr0 := (Polynomial.mem_roots hP_ne).mp hr
      rw [Polynomial.count_roots, rootMultiplicity_eq_one_of_deriv_ne_zero hP_ne hr0
        (derivative_eval_ne_zero_of_abs_eval_lt_two hq hsplit (by rw [hr0, abs_zero]; norm_num))]
    · simp [Multiset.count_eq_zero.mpr hr]
  have hcard : P.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hP_nodup, hP_split.natDegree_eq_card_roots]
  let t₀ : Fin P.natDegree → ℝ := P.roots.toFinset.orderEmbOfFin hcard
  have ht₀_mono : StrictMono t₀ := (P.roots.toFinset.orderEmbOfFin hcard).strictMono
  have ht₀_root : ∀ k, P.eval (t₀ k) = 0 := fun k ↦ by
    have hmem : t₀ k ∈ P.roots.toFinset := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin P.roots.toFinset hcard]
      exact Set.mem_range_self k
    exact (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hmem)
  let Ppos := P - Polynomial.C 2; let Pneg := P + Polynomial.C 2
  have hPpos_ne : Ppos ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
    dsimp [Ppos]; rw [Polynomial.natDegree_sub_C]; exact hq)
  have hPneg_ne : Pneg ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
    dsimp [Pneg]; rw [Polynomial.natDegree_add_C]; exact hq)
  let E : Finset ℝ := Ppos.roots.toFinset ∪ Pneg.roots.toFinset
  have hmem_E : ∀ x, x ∈ E ↔ |P.eval x| = 2 := fun x ↦ by
    simp only [E, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hPpos_ne,
      Polynomial.mem_roots hPneg_ne, Polynomial.IsRoot.def, Ppos, Pneg, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_C, sub_eq_zero, add_eq_zero_iff_eq_neg]
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hE_left_ne : ∀ k, (E.filter (· ≤ t₀ k)).Nonempty := fun k ↦ by
    obtain ⟨L, hLt, hL2⟩ := (exists_abs_eval_gt_two_left_and_right hq hP_split (t₀ k)).1
    obtain ⟨x, hx, hx2⟩ := intermediate_value_Icc' hLt.le
      (continuous_abs.comp P.continuous).continuousOn ⟨by simp [ht₀_root k], hL2.le⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨(hmem_E x).mpr hx2, hx.2⟩⟩
  have hE_right_ne : ∀ k, (E.filter (t₀ k ≤ ·)).Nonempty := fun k ↦ by
    obtain ⟨R, hRt, hR2⟩ := (exists_abs_eval_gt_two_left_and_right hq hP_split (t₀ k)).2
    obtain ⟨y, hy, hy2⟩ := intermediate_value_Icc hRt.le
      (continuous_abs.comp P.continuous).continuousOn ⟨by simp [ht₀_root k], hR2.le⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨(hmem_E y).mpr hy2, hy.1⟩⟩
  let α : Fin P.natDegree → ℝ := fun k ↦ (E.filter (· ≤ t₀ k)).max' (hE_left_ne k)
  let β : Fin P.natDegree → ℝ := fun k ↦ (E.filter (t₀ k ≤ ·)).min' (hE_right_ne k)
  have hα_mem : ∀ k, α k ∈ E ∧ α k ≤ t₀ k := fun k ↦ Finset.mem_filter.mp (Finset.max'_mem _ _)
  have hβ_mem : ∀ k, β k ∈ E ∧ t₀ k ≤ β k := fun k ↦ Finset.mem_filter.mp (Finset.min'_mem _ _)
  have hα_lt_t : ∀ k, α k < t₀ k := fun k ↦ lt_of_le_of_ne (hα_mem k).2 fun heq ↦ by
    have h2 := (hmem_E (α k)).mp (hα_mem k).1; rw [heq, ht₀_root k, abs_zero] at h2; norm_num at h2
  have ht_lt_β : ∀ k, t₀ k < β k := fun k ↦ lt_of_le_of_ne (hβ_mem k).2 fun heq ↦ by
    have h2 := (hmem_E (β k)).mp (hβ_mem k).1; rw [← heq, ht₀_root k, abs_zero] at h2
    norm_num at h2
  have hαβ_lt : ∀ k, α k < β k := fun k ↦ (hα_lt_t k).trans (ht_lt_β k)
  have hIoo_lt : ∀ k, ∀ x ∈ Set.Ioo (α k) (β k), |P.eval x| < 2 := fun k x hx ↦ by
    have hne2 : |P.eval x| ≠ 2 := fun h2 ↦ by
      rcases le_total x (t₀ k) with hle | hge
      · exact absurd hx.1 (not_lt.mpr (Finset.le_max' (E.filter (· ≤ t₀ k)) x
          (Finset.mem_filter.mpr ⟨(hmem_E x).mpr h2, hle⟩)))
      · exact absurd hx.2 (not_lt.mpr (Finset.min'_le (E.filter (t₀ k ≤ ·)) x
          (Finset.mem_filter.mpr ⟨(hmem_E x).mpr h2, hge⟩)))
    rcases lt_or_gt_of_ne hne2 with hlt | hgt
    · exact hlt
    · exfalso; rcases le_total x (t₀ k) with hle | hge
      · obtain ⟨z, hz, hz2⟩ := intermediate_value_Icc' hle
          (continuous_abs.comp P.continuous).continuousOn ⟨by simp [ht₀_root k], hgt.le⟩
        have hm := Finset.le_max' (E.filter (· ≤ t₀ k)) z
          (Finset.mem_filter.mpr ⟨(hmem_E z).mpr hz2, hz.2⟩)
        linarith [hx.1, hz.1, hm]
      · obtain ⟨z, hz, hz2⟩ := intermediate_value_Icc hge
          (continuous_abs.comp P.continuous).continuousOn ⟨by simp [ht₀_root k], hgt.le⟩
        have hm := Finset.min'_le (E.filter (t₀ k ≤ ·)) z
          (Finset.mem_filter.mpr ⟨(hmem_E z).mpr hz2, hz.1⟩)
        linarith [hx.2, hz.2, hm]
  have hderiv_Ioo : ∀ k, ∀ x ∈ Set.Ioo (α k) (β k), P.derivative.eval x ≠ 0 :=
    fun k x hx ↦ derivative_eval_ne_zero_of_abs_eval_lt_two hq hsplit (hIoo_lt k x hx)
  have hmono_band : ∀ k, StrictMonoOn P.eval (Set.Icc (α k) (β k)) ∨
      StrictAntiOn P.eval (Set.Icc (α k) (β k)) :=
    fun k ↦ strictMonoOrAntiOn_of_deriv_ne_zero (hderiv_Ioo k)
  have himg_band : ∀ k, P.eval '' Set.Icc (α k) (β k) = Set.Icc (-2) 2 := fun k ↦
    image_Icc_eq_neg_two_two (hαβ_lt k) (hmono_band k)
      ((hmem_E (α k)).mp (hα_mem k).1) ((hmem_E (β k)).mp (hβ_mem k).1)
  have hisBand : ∀ k, IsBand P (Set.Icc (α k) (β k)) := fun k ↦
    (isBand_iff P (Set.Icc (α k) (β k))).mpr
      ⟨α k, β k, hαβ_lt k, rfl, hmono_band k, himg_band k⟩
  have huniq_root : ∀ k, t₀ k ∈ Set.Ioo (α k) (β k) ∧ P.eval (t₀ k) = 0 ∧
      ∀ t ∈ Set.Icc (α k) (β k), P.eval t = 0 → t = t₀ k := fun k ↦ by
    refine ⟨⟨hα_lt_t k, ht_lt_β k⟩, ht₀_root k, fun t ht hPt ↦ ?_⟩
    have ht0_mem : t₀ k ∈ Set.Icc (α k) (β k) := ⟨(hα_lt_t k).le, (ht_lt_β k).le⟩
    rcases hmono_band k with hm | ha
    · exact hm.injOn ht ht0_mem (hPt.trans (ht₀_root k).symm)
    · exact ha.injOn ht ht0_mem (hPt.trans (ht₀_root k).symm)
  have hord : ∀ k₁ k₂, k₁ < k₂ → β k₁ ≤ α k₂ := fun k₁ k₂ hk ↦ by
    have ht₂_not_in : t₀ k₂ ∉ Set.Icc (α k₁) (β k₁) := fun hmem ↦
      (ht₀_mono hk).ne' ((huniq_root k₁).2.2 (t₀ k₂) hmem (ht₀_root k₂))
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht₂_not_in
    have hlt_β : β k₁ < t₀ k₂ := ht₂_not_in.resolve_left
      (not_lt.mpr (le_trans (hα_lt_t k₁).le (ht₀_mono hk).le))
    exact Finset.le_max' (E.filter (· ≤ t₀ k₂)) (β k₁)
      (Finset.mem_filter.mpr ⟨(hβ_mem k₁).1, hlt_β.le⟩)
  have hcover : {x : ℝ | |P.eval x| ≤ 2} = ⋃ k, Set.Icc (α k) (β k) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [Set.mem_ofPred_eq] at hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · let c := P.eval x; let Pc := P - Polynomial.C c
        have hPc_split := hsplit c (abs_le.mp hlt.le)
        have hPc_deg : Pc.natDegree = P.natDegree := Polynomial.natDegree_sub_C
        have hPc_ne : Pc ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hPc_deg ▸ hq)
        have hex_k : ∀ k, ∃ y ∈ Set.Ioo (α k) (β k), Pc.eval y = 0 := fun k ↦ by
          obtain ⟨y, hy, hyc⟩ := (himg_band k).symm.subset (Set.mem_Icc.mpr (abs_le.mp hlt.le))
          dsimp only at hyc
          refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, ?_⟩
          · intro h; subst h; have h2 := (hmem_E (α k)).mp (hα_mem k).1
            rw [hyc] at h2; exact hlt.ne h2
          · intro h; subst h; have h2 := (hmem_E (β k)).mp (hβ_mem k).1
            rw [hyc] at h2; exact hlt.ne h2
          · simp [Pc, c, hyc]
        choose y hy_Ioo hy_root using hex_k
        have hy_inj : Function.Injective y := fun k₁ k₂ heq_y ↦ by
          by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
          · linarith [(hy_Ioo k₁).2, (hy_Ioo k₂).1, hord k₁ k₂ h12, heq_y]
          · linarith [(hy_Ioo k₂).2, (hy_Ioo k₁).1, hord k₂ k₁ h21, heq_y]
        have hsub : Finset.univ.image y ⊆ Pc.roots.toFinset := fun z hz ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPc_ne).mpr (hy_root k))
        have himg_eq := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
          exact (Multiset.toFinset_card_le Pc.roots).trans_eq
            (by rw [← hPc_split.natDegree_eq_card_roots, hPc_deg]))
        have hx_root : x ∈ Pc.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPc_ne).mpr (by simp [Pc, c]))
        rw [← himg_eq] at hx_root; obtain ⟨k, _, hkx⟩ := Finset.mem_image.mp hx_root
        exact Set.mem_iUnion.mpr ⟨k, hkx ▸ Set.Ioo_subset_Icc_self (hy_Ioo k)⟩
      · exact mem_bands_of_abs_eq_two hq hαβ_lt hord hIoo_lt
          (fun k ↦ (hmem_E (α k)).mp (hα_mem k).1) (fun k ↦ (hmem_E (β k)).mp (hβ_mem k).1) heq
    · rw [Set.mem_iUnion] at hx; obtain ⟨k, hkx⟩ := hx
      have hx_im : P.eval x ∈ P.eval '' Set.Icc (α k) (β k) := ⟨x, hkx, rfl⟩
      rw [himg_band k] at hx_im; exact abs_le.mpr hx_im
  exact ⟨α, β, t₀, hαβ_lt, hord, hcover, hisBand, huniq_root, hderiv_Ioo⟩

private lemma strictMonoOrAntiOn_of_monotoneOrAntitone {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    {a b : ℝ} (hmono : MonotoneOn P.eval (Set.Icc a b) ∨ AntitoneOn P.eval (Set.Icc a b)) :
    StrictMonoOn P.eval (Set.Icc a b) ∨ StrictAntiOn P.eval (Set.Icc a b) := by
  have hnc : ∀ u v : ℝ, u < v → ∀ c : ℝ, ¬ (∀ x ∈ Set.Icc u v, P.eval x = c) := fun u v huv c hc ↦
    (Set.Icc_infinite huv) (Set.Finite.subset (Finset.finite_toSet _) fun x hx ↦ by
      have hdeg : 1 ≤ (P - Polynomial.C c).natDegree := by
        rw [Polynomial.natDegree_sub_C]; exact hq
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
        (Polynomial.ne_zero_of_natDegree_gt hdeg)).mpr (by simp [hc x hx])))
  rcases hmono with hm | ha
  · left; intro x hx y hy hxy
    refine lt_of_le_of_ne (hm hx hy hxy.le) fun heq ↦ hnc x y hxy (P.eval x) fun z hz ↦ by
      dsimp only at heq
      exact le_antisymm (heq ▸ hm ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hy hz.2)
        (hm hx ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hz.1)
  · right; intro x hx y hy hxy
    refine lt_of_le_of_ne (ha hx hy hxy.le) fun heq ↦ hnc x y hxy (P.eval x) fun z hz ↦ by
      dsimp only at heq
      exact le_antisymm (ha hx ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hz.1)
        (heq ▸ ha ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hy hz.2)

/-- Any nondegenerate interval $[a, b]$ ($a < b$) on which $P$ is monotone or antitone and maps
into $[-2, 2]$ lies inside a spectral band $[\alpha, \beta]$ of $P$. -/
theorem exists_isBand_superset_of_monotoneOn_or_antitoneOn {P : Polynomial ℝ}
    (hq : 1 ≤ P.natDegree) (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn P.eval (Set.Icc a b) ∨ AntitoneOn P.eval (Set.Icc a b))
    (himg : P.eval '' Set.Icc a b ⊆ Set.Icc (-2) 2) :
    ∃ α β : ℝ, IsBand P (Set.Icc α β) ∧ Set.Icc a b ⊆ Set.Icc α β := by
  have hstrict := strictMonoOrAntiOn_of_monotoneOrAntitone hq hmono
  let m : ℝ := (a + b) / 2
  have hm_Ioo : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have ha_mem : P.eval a ∈ Set.Icc (-2) 2 := himg ⟨a, Set.left_mem_Icc.mpr hab.le, rfl⟩
  have hb_mem : P.eval b ∈ Set.Icc (-2) 2 := himg ⟨b, Set.right_mem_Icc.mpr hab.le, rfl⟩
  have hm_lt : |P.eval m| < 2 := by
    have hm_Icc : m ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hm_Ioo
    rcases hstrict with hm | ha
    · exact abs_lt.mpr ⟨ha_mem.1.trans_lt (hm (Set.left_mem_Icc.mpr hab.le) hm_Icc hm_Ioo.1),
        (hm hm_Icc (Set.right_mem_Icc.mpr hab.le) hm_Ioo.2).trans_le hb_mem.2⟩
    · exact abs_lt.mpr ⟨hb_mem.1.trans_lt (ha hm_Icc (Set.right_mem_Icc.mpr hab.le) hm_Ioo.2),
        (ha (Set.left_mem_Icc.mpr hab.le) hm_Icc hm_Ioo.1).trans_le ha_mem.2⟩
  obtain ⟨α, β, _, _, _, hcover, hisBand, _, _⟩ := exists_bands_of_splits hq hsplit
  have hm_mem : m ∈ {x : ℝ | |P.eval x| ≤ 2} := hm_lt.le
  rw [hcover, Set.mem_iUnion] at hm_mem
  obtain ⟨k, hmk⟩ := hm_mem
  have hm_Ioo_k : m ∈ Set.Ioo (α k) (β k) := by
    obtain ⟨hα2, hβ2, _⟩ := (hisBand k).abs_eval_endpoints
    exact ⟨lt_of_le_of_ne hmk.1 (fun h ↦ hm_lt.ne (by rw [← h, hα2])),
      lt_of_le_of_ne hmk.2 (fun h ↦ hm_lt.ne (by rw [h, hβ2]))⟩
  have hα_lt : α k ≤ a := by
    by_contra hlt
    have hα_Icc : α k ∈ Set.Icc a b := ⟨(not_le.mp hlt).le, hm_Ioo_k.1.le.trans hm_Ioo.2.le⟩
    have hα_lt2 : |P.eval (α k)| < 2 := by
      rcases hstrict with hm | ha
      · exact abs_lt.mpr ⟨ha_mem.1.trans_lt (hm (Set.left_mem_Icc.mpr hab.le) hα_Icc
            (not_le.mp hlt)), (hm hα_Icc (Set.Ioo_subset_Icc_self hm_Ioo) hm_Ioo_k.1).trans
            (abs_lt.mp hm_lt).2⟩
      · exact abs_lt.mpr ⟨(abs_lt.mp hm_lt).1.trans (ha hα_Icc (Set.Ioo_subset_Icc_self hm_Ioo)
            hm_Ioo_k.1), (ha (Set.left_mem_Icc.mpr hab.le) hα_Icc (not_le.mp hlt)).trans_le
            ha_mem.2⟩
    exact hα_lt2.ne (hisBand k).abs_eval_endpoints.1
  have hβ_gt : b ≤ β k := by
    by_contra hlt
    have hβ_Icc : β k ∈ Set.Icc a b := ⟨hm_Ioo.1.le.trans hm_Ioo_k.2.le, (not_le.mp hlt).le⟩
    have hβ_lt2 : |P.eval (β k)| < 2 := by
      rcases hstrict with hm | ha
      · exact abs_lt.mpr ⟨(abs_lt.mp hm_lt).1.trans (hm (Set.Ioo_subset_Icc_self hm_Ioo) hβ_Icc
            hm_Ioo_k.2), (hm hβ_Icc (Set.right_mem_Icc.mpr hab.le) (not_le.mp hlt)).trans_le
            hb_mem.2⟩
      · exact abs_lt.mpr ⟨hb_mem.1.trans_lt (ha hβ_Icc (Set.right_mem_Icc.mpr hab.le)
            (not_le.mp hlt)), (ha (Set.Ioo_subset_Icc_self hm_Ioo) hβ_Icc hm_Ioo_k.2).trans
            (abs_lt.mp hm_lt).2⟩
    exact hβ_lt2.ne (hisBand k).abs_eval_endpoints.2.1
  exact ⟨α k, β k, hisBand k, Set.Icc_subset_Icc hα_lt hβ_gt⟩

/-- If $[a, b]$ ($a < b$) is a monotone or antitone interval mapping into $[-2, 2]$ whose endpoints
satisfy $|P(a)| = |P(b)| = 2$ and $P(a) \ne P(b)$, then $[a, b]$ is itself a spectral band of $P$.
-/
theorem isBand_of_monotoneOn_or_antitoneOn_of_abs_eval_eq_two {P : Polynomial ℝ}
    (hq : 1 ≤ P.natDegree) (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn P.eval (Set.Icc a b) ∨ AntitoneOn P.eval (Set.Icc a b))
    (himg : P.eval '' Set.Icc a b ⊆ Set.Icc (-2) 2)
    (ha : |P.eval a| = 2) (hb : |P.eval b| = 2) (hne : P.eval a ≠ P.eval b) :
    IsBand P (Set.Icc a b) := by
  obtain ⟨α, β, hband, hsub⟩ :=
    exists_isBand_superset_of_monotoneOn_or_antitoneOn hq hsplit hab hmono himg
  rw [isBand_iff] at hband
  rcases hband with ⟨α', β', hlt, hI, hmono_band, _⟩
  obtain ⟨rfl, rfl⟩ := isBand_endpoints_eq hlt hI
  have hstrict : StrictMonoOn P.eval (Set.Icc a b) ∨ StrictAntiOn P.eval (Set.Icc a b) :=
    hmono_band.imp (fun hm ↦ hm.mono hsub) (fun ha' ↦ ha'.mono hsub)
  rw [isBand_iff]
  refine ⟨a, b, hab, rfl, hstrict, ?_⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp ha with ha2 | ha2 <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hb with hb2 | hb2
  · exact absurd (ha2.trans hb2.symm) hne
  · refine Set.Subset.antisymm (fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ himg ⟨x, hx, rfl⟩) ?_
    have hivt := intermediate_value_Icc' hab.le P.continuousOn; rw [ha2, hb2] at hivt; exact hivt
  · refine Set.Subset.antisymm (fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ himg ⟨x, hx, rfl⟩) ?_
    have hivt := intermediate_value_Icc hab.le P.continuousOn; rw [ha2, hb2] at hivt; exact hivt
  · exact absurd (ha2.trans hb2.symm) hne

/-! ### Band Instantiations on Chebyshev and Periodic Trace Polynomials -/

private lemma isBand_quad_aux {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a < b)
    (hquad : ∀ x, (Polynomial.C c * Polynomial.X ^ 2 - 2 : Polynomial ℝ).eval x = c * x ^ 2 - 2)
    (hcase : (b ≤ 0 ∧ c * a ^ 2 - 2 = 2 ∧ c * b ^ 2 - 2 = -2) ∨
      (0 ≤ a ∧ c * a ^ 2 - 2 = -2 ∧ c * b ^ 2 - 2 = 2)) :
    IsBand (Polynomial.C c * Polynomial.X ^ 2 - 2 : Polynomial ℝ) (Set.Icc a b) := by
  have hcont : ContinuousOn (Polynomial.C c * Polynomial.X ^ 2 - 2 : Polynomial ℝ).eval
      (Set.Icc a b) := (Polynomial.continuous _).continuousOn
  rcases hcase with ⟨hb0, ha2, hb2⟩ | ⟨ha0, ha2, hb2⟩
  · rw [isBand_iff]
    refine ⟨a, b, hab, rfl, Or.inr fun x hx y hy hxy ↦ ?_, ?_⟩
    · dsimp only; rw [hquad x, hquad y]; nlinarith [hc, hx.2, hy.2]
    · refine Set.Subset.antisymm (fun _ ⟨x, hx, hfx⟩ ↦ ?_) ?_
      · dsimp only at hfx; rw [← hfx, hquad x]
        have hx2_le : x ^ 2 ≤ a ^ 2 := by nlinarith [hx.1, hx.2, hb0]
        have hb2_le : b ^ 2 ≤ x ^ 2 := by nlinarith [hx.2, hb0]
        exact ⟨by nlinarith [hc, hb2, hb2_le], by nlinarith [hc, ha2, hx2_le]⟩
      · have hivt := intermediate_value_Icc' hab.le hcont
        rw [hquad b, hquad a, ha2, hb2] at hivt; exact hivt
  · rw [isBand_iff]
    refine ⟨a, b, hab, rfl, Or.inl fun x hx y hy hxy ↦ ?_, ?_⟩
    · dsimp only; rw [hquad x, hquad y]; nlinarith [hc, hx.1, hy.1]
    · refine Set.Subset.antisymm (fun _ ⟨x, hx, hfx⟩ ↦ ?_) ?_
      · dsimp only at hfx; rw [← hfx, hquad x]
        have ha2_le : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, ha0]
        have hx2_le : x ^ 2 ≤ b ^ 2 := by nlinarith [hx.1, hx.2, ha0]
        exact ⟨by nlinarith [hc, ha2, ha2_le], by nlinarith [hc, hb2, hx2_le]⟩
      · have hivt := intermediate_value_Icc hab.le hcont
        rw [hquad a, hquad b, ha2, hb2] at hivt; exact hivt

private lemma two_mul_chebyshev_T_two_eq :
    2 * Polynomial.Chebyshev.T ℝ 2 = Polynomial.C 4 * Polynomial.X ^ 2 - 2 := by
  rw [Polynomial.Chebyshev.T_two]; simp only [map_ofNat]; ring

/-- The left interval $[-1, 0]$ is a spectral band of $2 T_2(X) = 4 X^2 - 2$. -/
theorem isBand_two_mul_chebyshev_T_two_left :
    IsBand (2 * Polynomial.Chebyshev.T ℝ 2) (Set.Icc (-1) 0) := by
  rw [two_mul_chebyshev_T_two_eq]; exact isBand_quad_aux (by norm_num) (by norm_num)
    (fun x ↦ by simp) (Or.inl ⟨le_rfl, by norm_num, by norm_num⟩)

/-- The right interval $[0, 1]$ is a spectral band of $2 T_2(X) = 4 X^2 - 2$. -/
theorem isBand_two_mul_chebyshev_T_two_right :
    IsBand (2 * Polynomial.Chebyshev.T ℝ 2) (Set.Icc 0 1) := by
  rw [two_mul_chebyshev_T_two_eq]; exact isBand_quad_aux (by norm_num) (by norm_num)
    (fun x ↦ by simp) (Or.inr ⟨le_rfl, by norm_num, by norm_num⟩)

/-- The left interval $[-2, 0]$ is a spectral band of $X^2 - 2$. -/
theorem isBand_X_sq_sub_two_left :
    IsBand (Polynomial.X ^ 2 - 2 : Polynomial ℝ) (Set.Icc (-2) 0) := by
  rw [show (Polynomial.X ^ 2 - 2 : Polynomial ℝ) = Polynomial.C 1 * Polynomial.X ^ 2 - 2 by simp]
  exact isBand_quad_aux zero_lt_one (by norm_num) (fun x ↦ by simp)
    (Or.inl ⟨le_rfl, by norm_num, by norm_num⟩)

/-- The right interval $[0, 2]$ is a spectral band of $X^2 - 2$. -/
theorem isBand_X_sq_sub_two_right :
    IsBand (Polynomial.X ^ 2 - 2 : Polynomial ℝ) (Set.Icc 0 2) := by
  rw [show (Polynomial.X ^ 2 - 2 : Polynomial ℝ) = Polynomial.C 1 * Polynomial.X ^ 2 - 2 by simp]
  exact isBand_quad_aux zero_lt_one (by norm_num) (fun x ↦ by simp)
    (Or.inr ⟨le_rfl, by norm_num, by norm_num⟩)

/-- Specialization of the Floquet band decomposition to the $q$-step discrete Schrödinger trace
polynomial `tracePoly b q` for any $q \ge 1$. -/
theorem exists_bands_tracePoly (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (α β t₀ : Fin q → ℝ), (∀ k, α k < β k) ∧ (∀ k₁ k₂, k₁ < k₂ → β k₁ ≤ α k₂) ∧
      {x : ℝ | |(tracePoly b q).eval x| ≤ 2} = ⋃ k, Set.Icc (α k) (β k) ∧
      (∀ k, IsBand (tracePoly b q) (Set.Icc (α k) (β k))) ∧
      (∀ k, t₀ k ∈ Set.Ioo (α k) (β k) ∧ (tracePoly b q).eval (t₀ k) = 0 ∧
        ∀ t ∈ Set.Icc (α k) (β k), (tracePoly b q).eval t = 0 → t = t₀ k) ∧
      (∀ k, ∀ x ∈ Set.Ioo (α k) (β k), (tracePoly b q).derivative.eval x ≠ 0) := by
  have hdeg : (tracePoly b q).natDegree = q := natDegree_tracePoly b hq
  obtain ⟨α, β, t₀, h1, h2, h3, h4, h5, h6⟩ :=
    exists_bands_of_splits (by omega : 1 ≤ (tracePoly b q).natDegree)
      (fun c hc ↦ splits_tracePoly_sub_C b hq hc)
  let e : Fin q ≃ Fin (tracePoly b q).natDegree := Fin.castOrderIso hdeg.symm |>.toEquiv
  refine ⟨α ∘ e, β ∘ e, t₀ ∘ e, fun k ↦ h1 (e k), fun k₁ k₂ hk ↦ h2 (e k₁) (e k₂) hk,
    ?_, fun k ↦ h4 (e k), fun k ↦ h5 (e k), fun k ↦ h6 (e k)⟩
  rw [h3]; ext x; simp only [Set.mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩

end JacobiOperator
