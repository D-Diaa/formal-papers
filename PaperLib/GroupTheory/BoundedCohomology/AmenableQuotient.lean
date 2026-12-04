module

public import PaperLib.GroupTheory.BoundedCohomology.Comparison
public import PaperLib.GroupTheory.GroupCohomology.InnerConjugation

/-!
# Amenable-Quotient Bounded Cohomology and Conjugation-Invariant Defect Exactness

Gromov's amenable-quotient theorem in bounded cohomology (via homogeneous prism homotopies and
left-invariant means on `G ⧸ N`) and conjugation-invariant degree-`2` defect exact sequences for
normal subgroups `N ◁ G`.

## Main declarations

* `groupCohomology.boundedCohomologyPullback`, `groupCohomology.hqmConjAction`,
  `groupCohomology.conjInvariantHQM`, `groupCohomology.hqmRestrictionMap`,
  `groupCohomology.boundedCohomologyConjAct`, `groupCohomology.boundedCohomologyConjInvariants`,
  `groupCohomology.boundedCohomologyRestriction`,
  `groupCohomology.boundedCohomologyRestrictionToConjInvariants`,
  `groupCohomology.hqmDefectMapConjInvariants`, `groupCohomology.comparisonMapConjInvariants`.
* `groupCohomology.ker_hqmDefectMapConjInvariants`,
  `groupCohomology.hqmDefectMapConjInvariants_injective_of_subsingleton_addHom`,
  `groupCohomology.range_hqmDefectMapConjInvariants_eq_ker_comparisonMap_of_vanishing_H1`,
  `groupCohomology.range_hqmDefectMapConjInvariants_eq_ker_comparisonMap_of_subsingleton_addHom`.
* `groupCohomology.boundedCohomologyMap_subtype_injective_of_amenable_quotient`,
  `groupCohomology.boundedCohomologyRestrictionToConjInvariants_injective_of_amenable_quotient`,
  `groupCohomology.norm_le_norm_boundedD_one`,
  `groupCohomology.boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient`,
  `groupCohomology.boundedCohomologyRestrictionToConjInvariants_two_bijective_of_amenable_quotient`,
  `groupCohomology.nontrivial_boundedCohomologyConjInvariants_two_freeGroup`.
-/

@[expose] public section

open CategoryTheory Finset
open scoped lp ENNReal BoundedContinuousFunction

namespace groupCohomology

/-! ### 0. Homogeneous Bounded Cochains, Prism Homotopy, and Inner Conjugation -/

section HomogeneousCochains

private lemma val_succAbove_cases {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (i.val < p.val ∧ (p.succAbove i).val = i.val) ∨
      (p.val ≤ i.val ∧ (p.succAbove i).val = i.val + 1) := by
  by_cases h : i.val < p.val
  · exact .inl ⟨h, by rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.2 h), Fin.val_castSucc]⟩
  · exact .inr ⟨Nat.not_lt.1 h, by
      rw [Fin.succAbove_of_le_castSucc p i (Fin.le_iff_val_le_val.2 (Nat.not_lt.1 h)),
        Fin.val_succ]⟩

private lemma fin_sum_castSucc_sub_succ {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (F : Fin (m + 2) → M),
      (∑ j : Fin (m + 1), (F j.castSucc - F j.succ)) = F 0 - F (Fin.last (m + 1))
  | 0, _ => by rw [Fin.sum_univ_one]; rfl
  | m + 1, F => by
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin (m + 1), (F i.castSucc.castSucc - F i.castSucc.succ))
      = F 0 - F (Fin.last (m + 1)).castSucc from (Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]).trans
        (fin_sum_castSucc_sub_succ m (fun q ↦ F q.castSucc)), Fin.succ_last]; abel

private def homPrismOffDiagEquiv (n : ℕ) :
    Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) where
  toFun ub :=
    if h : ub.1.val ≤ ub.2.val then (ub.2.succ, ⟨ub.1.val, Nat.lt_of_le_of_lt h ub.2.isLt⟩)
    else (ub.2.castSucc, ⟨ub.1.val - 1, by omega⟩)
  invFun ja := if h : ja.2.val < ja.1.val then (ja.2.castSucc, ⟨ja.1.val - 1, by omega⟩)
    else (ja.2.succ, ⟨ja.1.val, by omega⟩)
  left_inv := fun ⟨u, b⟩ ↦ by
    by_cases h : u.val ≤ b.val
    · simp only [h, ↓reduceDIte, Fin.val_succ, Nat.lt_succ_of_le h]; ext <;> simp
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, show ¬ u.val - 1 < b.val by omega]
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
  right_inv := fun ⟨j, a⟩ ↦ by
    by_cases h : a.val < j.val
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, show a.val ≤ j.val - 1 by omega]
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
    · simp only [h, ↓reduceDIte, Fin.val_succ, show ¬ a.val + 1 ≤ j.val by omega]; ext <;> simp

private def homD {G : Type*} {n : ℕ} (f : (Fin (n + 1) → G) → ℝ) : (Fin (n + 2) → G) → ℝ :=
  fun v ↦ ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * f (v ∘ i.succAbove)

private lemma homD_add {G : Type*} {n : ℕ} (f₁ f₂ : (Fin (n + 1) → G) → ℝ) (v : Fin (n + 2) → G) :
    homD (fun x ↦ f₁ x + f₂ x) v = homD f₁ v + homD f₂ v := by
  simp only [homD, mul_add, Finset.sum_add_distrib]

private lemma homD_sub {G : Type*} {n : ℕ} (f₁ f₂ : (Fin (n + 1) → G) → ℝ) (v : Fin (n + 2) → G) :
    homD (fun x ↦ f₁ x - f₂ x) v = homD f₁ v - homD f₂ v := by
  simp only [homD, mul_sub, Finset.sum_sub_distrib]

private def mapPrismTuple {G : Type*} (r : G → G) (n : ℕ) (j : Fin (n + 1))
    (x : Fin (n + 1) → G) : Fin (n + 2) → G :=
  fun i ↦ if h : i.val ≤ j.val then x ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩
    else r (x ⟨i.val - 1, by omega⟩)

private def homPrism {G : Type*} (r : G → G) (n : ℕ) (f : (Fin (n + 2) → G) → ℝ) :
    (Fin (n + 1) → G) → ℝ := fun x ↦ ∑ j : Fin (n + 1), (-1 : ℝ) ^ j.val * f (mapPrismTuple r n j x)

private lemma homPrism_succ_homD_add_homD_homPrism {G : Type*} (r : G → G) (n : ℕ)
    (f : (Fin (n + 2) → G) → ℝ) (x : Fin (n + 2) → G) :
    homPrism r (n + 1) (homD f) x + homD (homPrism r n f) x = f (r ∘ x) - f x := by
  let M : Fin (n + 2) → Fin (n + 3) → ℝ := fun j p ↦
    (-1 : ℝ) ^ (j.val + p.val) * f (mapPrismTuple r (n + 1) j x ∘ p.succAbove)
  let W : Fin (n + 3) → ℝ := fun q ↦
    f (fun i : Fin (n + 2) ↦ if i.val < q.val then x i else r (x i))
  have hL : homPrism r (n + 1) (homD f) x = ∑ j : Fin (n + 2), ∑ p : Fin (n + 3), M j p := by
    simp only [homPrism, homD, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [M]; rw [pow_add, mul_assoc]
  have hR : homD (homPrism r n f) x = ∑ u : Fin (n + 2), ∑ b : Fin (n + 1),
      (-1 : ℝ) ^ (u.val + b.val) * f (mapPrismTuple r n b (x ∘ u.succAbove)) := by
    simp only [homD, homPrism, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [pow_add, mul_assoc]
  have hdiag : ∀ (j : Fin (n + 2)) (p : Fin (n + 3)),
      (p.val = j.val ∨ p.val = j.val + 1) →
      mapPrismTuple r (n + 1) j x ∘ p.succAbove =
        fun i : Fin (n + 2) ↦ if i.val < p.val then x i else r (x i) := fun j p hp ↦ by
    ext i; have hv := val_succAbove_cases p i
    simp only [Function.comp_apply, mapPrismTuple]; split_ifs with h1 h2 h2 <;> try omega
    · exact congrArg x (Fin.ext (by dsimp only; omega))
    · exact congrArg r (congrArg x (Fin.ext (by dsimp only; omega)))
  have hsplit : (∑ j : Fin (n + 2), ∑ p : Fin (n + 3), M j p) =
      (∑ j : Fin (n + 2), (W j.castSucc - W j.succ)) +
        ∑ j : Fin (n + 2), ∑ a : Fin (n + 1), M j (j.castSucc.succAbove (j.succAbove a)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_succAbove (M j) j.castSucc,
      Fin.sum_univ_succAbove (fun q ↦ M j (j.castSucc.succAbove q)) j,
      Fin.succAbove_of_le_castSucc _ _ (le_refl _), ← add_assoc]; congr 1
    have hd1 : M j j.castSucc = W j.castSucc := by
      dsimp only [M, W]; rw [hdiag j j.castSucc (.inl rfl), Fin.val_castSucc, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_mul]
    have hd2 : M j j.succ = -W j.succ := by
      dsimp only [M, W]; rw [hdiag j j.succ (.inr rfl), Fin.val_succ, ← add_assoc, ← two_mul,
        pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
    rw [hd1, hd2, sub_eq_add_neg]
  have hmt_eq : ∀ (u : Fin (n + 2)) (b : Fin (n + 1)) (j : Fin (n + 2)) (p : Fin (n + 3)),
      ((u.val ≤ b.val ∧ j.val = b.val + 1 ∧ p.val = u.val) ∨
        (b.val < u.val ∧ j.val = b.val ∧ p.val = u.val + 1)) →
      mapPrismTuple r (n + 1) j x ∘ p.succAbove = mapPrismTuple r n b (x ∘ u.succAbove) := by
    intro u b j p hjp; ext i; have hv := val_succAbove_cases p i
    simp only [Function.comp_apply, mapPrismTuple]; split_ifs with h1 h2 h2 <;> try omega
    · have hv2 := val_succAbove_cases u ⟨i.val, Nat.lt_of_le_of_lt h2 b.isLt⟩
      exact congrArg x (Fin.ext (by dsimp only at hv2 ⊢; omega))
    · have hv2 := val_succAbove_cases u ⟨i.val - 1, by omega⟩
      exact congrArg r (congrArg x (Fin.ext (by dsimp only at hv2 ⊢; omega)))
  have hcancel : (∑ j : Fin (n + 2), ∑ a : Fin (n + 1),
        M j (j.castSucc.succAbove (j.succAbove a))) +
      (∑ u : Fin (n + 2), ∑ b : Fin (n + 1),
        (-1 : ℝ) ^ (u.val + b.val) * f (mapPrismTuple r n b (x ∘ u.succAbove))) = 0 := by
    let F : Fin (n + 2) × Fin (n + 1) → ℝ :=
      fun ja ↦ M ja.1 (ja.1.castSucc.succAbove (ja.1.succAbove ja.2))
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (homPrismOffDiagEquiv n) F, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨u, b⟩ _ ↦ ?_
    dsimp only [homPrismOffDiagEquiv, Equiv.coe_fn_mk, F, M]
    by_cases hub : u.val ≤ b.val
    · simp only [hub, ↓reduceDIte]
      have hp : b.succ.castSucc.succAbove
          (b.succ.succAbove ⟨u.val, Nat.lt_of_le_of_lt hub b.isLt⟩) = u.castSucc := by
        have hv1 := val_succAbove_cases b.succ ⟨u.val, Nat.lt_of_le_of_lt hub b.isLt⟩
        have hv2 := val_succAbove_cases b.succ.castSucc
          (b.succ.succAbove ⟨u.val, Nat.lt_of_le_of_lt hub b.isLt⟩)
        exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hv1 hv2 ⊢; omega)
      rw [hp, hmt_eq u b b.succ u.castSucc (.inl ⟨hub, rfl, rfl⟩), Fin.val_succ, Fin.val_castSucc,
        show b.val + 1 + u.val = (u.val + b.val) + 1 by omega, pow_succ]; ring
    · simp only [hub, ↓reduceDIte]
      have hp : b.castSucc.castSucc.succAbove (b.castSucc.succAbove ⟨u.val - 1, by omega⟩) =
          u.succ := by
        have hv1 := val_succAbove_cases b.castSucc ⟨u.val - 1, by omega⟩
        have hv2 := val_succAbove_cases b.castSucc.castSucc
          (b.castSucc.succAbove ⟨u.val - 1, by omega⟩)
        exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hv1 hv2 ⊢; omega)
      rw [hp, hmt_eq u b b.castSucc u.succ (.inr ⟨by omega, rfl, rfl⟩), Fin.val_castSucc,
        Fin.val_succ, show b.val + (u.val + 1) = (u.val + b.val) + 1 by omega, pow_succ]; ring
  rw [hL, hR, hsplit, fin_sum_castSucc_sub_succ (n + 1) W, add_assoc, hcancel, add_zero]
  exact congrArg₂ (· - ·) (by dsimp only [W]; congr 1)
    (by dsimp only [W]; congr 1; ext i; exact ite_eq_left_iff.2 fun h ↦ (h i.isLt).elim)

private lemma abs_homPrism_le {G : Type*} (r : G → G) (n : ℕ) {f : (Fin (n + 2) → G) → ℝ}
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : Fin (n + 1) → G) : |homPrism r n f x| ≤ (n + 1 : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ show |(-1 : ℝ) ^ _ * f _| ≤ C by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hC _).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

private def inhomToHomFun {G : Type*} [Group G] {n : ℕ} (c : (Fin n → G) → ℝ) :
    (Fin (n + 1) → G) → ℝ := fun v ↦ c (fun i : Fin n ↦ (v i.castSucc)⁻¹ * v i.succ)

private lemma abs_inhomToHomFun_le {G : Type*} [Group G] {n : ℕ} (c : ℓ^∞(Fin n → G, ℝ))
    (v : Fin (n + 1) → G) : |inhomToHomFun (c : (Fin n → G) → ℝ) v| ≤ ‖c‖ := by
  rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero c _

private def partialProdTuple {G : Type*} [Monoid G] : {n : ℕ} → (Fin n → G) → Fin (n + 1) → G
  | 0, _, _ => 1
  | _ + 1, g, i => Fin.cases 1 (fun j ↦ g 0 * partialProdTuple (fun k ↦ g k.succ) j) i

private lemma partialProdTuple_zero {G : Type*} [Monoid G] {n : ℕ} (g : Fin n → G) :
    partialProdTuple g 0 = 1 := by cases n <;> rfl

private lemma partialProdTuple_inv_mul_succ {G : Type*} [Group G] :
    ∀ {n : ℕ} (g : Fin n → G) (i : Fin n),
      (partialProdTuple g i.castSucc)⁻¹ * partialProdTuple g i.succ = g i
  | 0, _, i => i.elim0
  | _ + 1, g, i => Fin.cases
      (by change (partialProdTuple g 0)⁻¹ * (g 0 * partialProdTuple (fun k ↦ g k.succ) 0) = g 0
          rw [partialProdTuple_zero, partialProdTuple_zero, inv_one, one_mul, mul_one])
      (fun j ↦ by
        change (g 0 * partialProdTuple (fun k ↦ g k.succ) j.castSucc)⁻¹ *
          (g 0 * partialProdTuple (fun k ↦ g k.succ) j.succ) = g j.succ
        rw [mul_inv_rev, mul_assoc, ← mul_assoc (g 0)⁻¹ (g 0), inv_mul_cancel, one_mul]
        exact partialProdTuple_inv_mul_succ (fun k ↦ g k.succ) j) i

private lemma partialProdTuple_eq_mul_of_ratios {G : Type*} [Group G] :
    ∀ {n : ℕ} (v : Fin (n + 1) → G) (i : Fin (n + 1)),
      v 0 * partialProdTuple (fun k : Fin n ↦ (v k.castSucc)⁻¹ * v k.succ) i = v i
  | 0, v, i => by rw [Fin.eq_zero i, partialProdTuple_zero, mul_one]
  | n + 1, v, i => Fin.cases (by rw [partialProdTuple_zero, mul_one]) (fun j ↦ by
      change v 0 * (((v 0)⁻¹ * v 1) *
        partialProdTuple (fun k : Fin n ↦ (v k.succ.castSucc)⁻¹ * v k.succ.succ) j) = v j.succ
      rw [← mul_assoc, mul_inv_cancel_left]
      exact partialProdTuple_eq_mul_of_ratios (fun k ↦ v k.succ) j) i

private lemma partialProdTuple_comp_succAbove_succ {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (g : Fin (n + 1) → G) (j : Fin (n + 1)),
      partialProdTuple g ∘ j.succ.succAbove = partialProdTuple (Fin.contractNth j (· * ·) g)
  | 0, g, j => by rw [Fin.eq_zero j]; ext i; rw [Fin.eq_zero i]; rfl
  | n + 1, g, j => by
    ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
    · change partialProdTuple g (j.succ.succAbove 0) = 1
      rw [Fin.succAbove_of_castSucc_lt _ _
        (show (0 : Fin (n + 2)).castSucc < j.succ from Fin.lt_def.2 (Nat.succ_pos _))]
      exact partialProdTuple_zero g
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have hs : (0 : Fin (n + 2)).succ.succAbove k.succ = k.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
        simp only [Function.comp_apply, hs]
        change g 0 * (g 1 * partialProdTuple (fun m ↦ g m.succ.succ) k) =
          Fin.contractNth (0 : Fin (n + 2)) (· * ·) g 0 *
            partialProdTuple (fun m ↦ Fin.contractNth (0 : Fin (n + 2)) (· * ·) g m.succ) k
        rw [show Fin.contractNth (0 : Fin (n + 2)) (· * ·) g 0 = g 0 * g 1 by
            simpa using Fin.contractNth_apply_of_eq (0 : Fin (n + 2)) (· * ·) g 0 rfl,
          show (fun m : Fin n ↦ Fin.contractNth (0 : Fin (n + 2)) (· * ·) g m.succ) =
            fun m ↦ g m.succ.succ from funext fun m ↦
              Fin.contractNth_apply_of_gt (0 : Fin (n + 2)) (· * ·) g m.succ (Nat.succ_pos m.val),
          mul_assoc]
      · have hs : j'.succ.succ.succAbove k.succ = (j'.succ.succAbove k).succ := by
          have hv1 := val_succAbove_cases j'.succ.succ k.succ
          have hv2 := val_succAbove_cases j'.succ k
          exact Fin.ext (by simp only [Fin.val_succ] at hv1 hv2 ⊢; omega)
        simp only [Function.comp_apply, hs]
        change g 0 * partialProdTuple (fun m ↦ g m.succ) (j'.succ.succAbove k) =
          Fin.contractNth j'.succ (· * ·) g 0 *
            partialProdTuple (fun m ↦ Fin.contractNth j'.succ (· * ·) g m.succ) k
        rw [Fin.contractNth_apply_of_lt j'.succ (· * ·) g 0 (Nat.succ_pos j'.val),
          show (fun m : Fin n ↦ Fin.contractNth j'.succ (· * ·) g m.succ) =
            Fin.contractNth j' (· * ·) (fun m ↦ g m.succ) from funext fun m ↦ by
              rcases lt_trichotomy m.val j'.val with hlt | heq | hgt
              · rw [Fin.contractNth_apply_of_lt j'.succ _ g m.succ (Nat.succ_lt_succ hlt),
                  Fin.contractNth_apply_of_lt j' _ (fun m ↦ g m.succ) m hlt]; rfl
              · rw [Fin.contractNth_apply_of_eq j'.succ _ g m.succ (by simp [heq]),
                  Fin.contractNth_apply_of_eq j' _ (fun m ↦ g m.succ) m heq]; rfl
              · rw [Fin.contractNth_apply_of_gt j'.succ _ g m.succ (Nat.succ_lt_succ hgt),
                  Fin.contractNth_apply_of_gt j' _ (fun m ↦ g m.succ) m hgt],
          ← partialProdTuple_comp_succAbove_succ (fun m ↦ g m.succ) j']; rfl

private def homToInhomFun {G : Type*} [Monoid G] {n : ℕ} (f : (Fin (n + 1) → G) → ℝ) :
    (Fin n → G) → ℝ := fun g ↦ f (partialProdTuple g)

private lemma inhomToHomFun_left_inv {G : Type*} [Group G] {n : ℕ} (c : (Fin n → G) → ℝ)
    (g : G) (v : Fin (n + 1) → G) : inhomToHomFun c (fun i ↦ g * v i) = inhomToHomFun c v := by
  dsimp only [inhomToHomFun]; congr 1; ext i; group

private lemma homToInhomFun_inhomToHomFun {G : Type*} [Group G] {n : ℕ} (c : (Fin n → G) → ℝ) :
    homToInhomFun (inhomToHomFun c) = c :=
  funext fun g ↦ congrArg c (funext fun i ↦ partialProdTuple_inv_mul_succ g i)

private lemma inhomToHomFun_homToInhomFun {G : Type*} [Group G] {n : ℕ}
    {f : (Fin (n + 1) → G) → ℝ} (hf : ∀ (g : G) (v : Fin (n + 1) → G), f (fun i ↦ g * v i) = f v) :
    inhomToHomFun (homToInhomFun f) = f := funext fun v ↦ by
  dsimp only [inhomToHomFun, homToInhomFun]
  rw [← hf (v 0)]; exact congrArg f (funext fun i ↦ partialProdTuple_eq_mul_of_ratios v i)

private lemma homToInhomFun_homD_eq_boundedD {G : Type*} [Group G] {n : ℕ}
    {f : (Fin (n + 1) → G) → ℝ}
    (hf : ∀ (g : G) (v : Fin (n + 1) → G), f (fun i ↦ g * v i) = f v)
    (c : ℓ^∞(Fin n → G, ℝ)) (hc : (c : (Fin n → G) → ℝ) = homToInhomFun f) (g : Fin (n + 1) → G) :
    homToInhomFun (homD f) g = boundedD (Representation.trivial ℝ G ℝ) n c g := by
  rw [boundedD_apply, Representation.isTrivial_apply]; dsimp only [homToInhomFun, homD]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    show partialProdTuple g ∘ (0 : Fin (n + 2)).succAbove =
      fun j ↦ g 0 * partialProdTuple (fun k ↦ g k.succ) j from funext fun _ ↦ rfl, hf (g 0)]
  refine congrArg₂ (· + ·) (congrFun hc (fun i ↦ g i.succ)).symm (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Fin.val_succ, partialProdTuple_comp_succAbove_succ, smul_eq_mul]
  exact congrArg _ (congrFun hc (Fin.contractNth j (· * ·) g)).symm

private lemma homD_inhomToHomFun {G : Type*} [Group G] {n : ℕ} (c : ℓ^∞(Fin n → G, ℝ)) :
    homD (inhomToHomFun (c : (Fin n → G) → ℝ)) =
      inhomToHomFun (boundedD (Representation.trivial ℝ G ℝ) n c : (Fin (n + 1) → G) → ℝ) := by
  have hinv : ∀ (g : G) (v : Fin (n + 2) → G),
      homD (inhomToHomFun (c : (Fin n → G) → ℝ)) (fun i ↦ g * v i) =
        homD (inhomToHomFun (c : (Fin n → G) → ℝ)) v := fun g v ↦
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (inhomToHomFun_left_inv c g (v ∘ i.succAbove))
  rw [← inhomToHomFun_homToInhomFun hinv]
  exact congrArg inhomToHomFun (funext fun g ↦ homToInhomFun_homD_eq_boundedD
    (inhomToHomFun_left_inv c) c (homToInhomFun_inhomToHomFun c).symm g)

private lemma inhomToHomFun_comp_monoidHom {G H : Type*} [Group G] [Group H] (θ : H →* G)
    {n : ℕ} (c : (Fin n → G) → ℝ) (v : Fin (n + 1) → H) :
    inhomToHomFun (fun h ↦ c (θ ∘ h)) v = inhomToHomFun c (θ ∘ v) := by
  dsimp only [inhomToHomFun]; congr 1; ext i; simp [Function.comp_apply, map_mul, map_inv]

private noncomputable def boundedCocyclesPullback {H K : Type*} [Monoid H] [Monoid K]
    (θ : H →* K) (n : ℕ) :
    boundedCocycles (Representation.trivial ℝ K ℝ) n →ₗ[ℝ]
      boundedCocycles (Representation.trivial ℝ H ℝ) n :=
  boundedCocyclesMap (ρ_V := Representation.trivial ℝ K ℝ) (ρ_W := Representation.trivial ℝ H ℝ)
    θ (ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ by simp) n

@[simp] private lemma coe_boundedCocyclesPullback_apply {H K : Type*} [Monoid H] [Monoid K]
    (θ : H →* K) (n : ℕ) (z : boundedCocycles (Representation.trivial ℝ K ℝ) n) :
    (boundedCocyclesPullback θ n z : ℓ^∞(Fin n → H, ℝ)) =
      boundedCochainMap θ (ContinuousLinearMap.id ℝ ℝ) n (z : ℓ^∞(Fin n → K, ℝ)) := rfl

/-- Bounded pullback `H_b^n(K; ℝ) →ₗ[ℝ] H_b^n(H; ℝ)` along `θ : H →* K` on trivial `ℝ`-modules. -/
noncomputable def boundedCohomologyPullback {H K : Type*} [Monoid H] [Monoid K]
    (θ : H →* K) (n : ℕ) :
    BoundedCohomology (Representation.trivial ℝ K ℝ) n →ₗ[ℝ]
      BoundedCohomology (Representation.trivial ℝ H ℝ) n :=
  boundedCohomologyMap (ρ_V := Representation.trivial ℝ K ℝ) (ρ_W := Representation.trivial ℝ H ℝ)
    θ (ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ by simp) n

/-- Definitional unfolding of `boundedCohomologyPullback`. -/
theorem boundedCohomologyPullback_def {H K : Type*} [Monoid H] [Monoid K] (θ : H →* K) (n : ℕ) :
    boundedCohomologyPullback θ n = boundedCohomologyMap (ρ_V := Representation.trivial ℝ K ℝ)
      (ρ_W := Representation.trivial ℝ H ℝ) θ (ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ by simp) n :=
  rfl

/-- Evaluation of `boundedCohomologyPullback` on a cocycle class `π_b^n(z)`. -/
@[simp, grind =] theorem boundedCohomologyPullback_boundedCohomologyπ {H K : Type*} [Monoid H]
    [Monoid K] (θ : H →* K) (n : ℕ) (z : boundedCocycles (Representation.trivial ℝ K ℝ) n) :
    boundedCohomologyPullback θ n (boundedCohomologyπ (Representation.trivial ℝ K ℝ) n z) =
      boundedCohomologyπ (Representation.trivial ℝ H ℝ) n
        (boundedCocyclesMap (ρ_V := Representation.trivial ℝ K ℝ)
          (ρ_W := Representation.trivial ℝ H ℝ) θ (ContinuousLinearMap.id ℝ ℝ)
          (fun _ _ ↦ by simp) n z) := rfl

private lemma boundedCohomologyPullback_boundedCohomologyπ_eq {H K : Type*} [Monoid H]
    [Monoid K] (θ : H →* K) (n : ℕ) (z : boundedCocycles (Representation.trivial ℝ K ℝ) n) :
    boundedCohomologyPullback θ n (boundedCohomologyπ (Representation.trivial ℝ K ℝ) n z) =
      boundedCohomologyπ (Representation.trivial ℝ H ℝ) n (boundedCocyclesPullback θ n z) := rfl

private lemma boundedCohomologyPullback_comp {H K L : Type*} [Monoid H] [Monoid K] [Monoid L]
    (θ₂ : H →* K) (θ₁ : K →* L) (n : ℕ) :
    boundedCohomologyPullback (θ₁.comp θ₂) n =
      (boundedCohomologyPullback θ₂ n).comp (boundedCohomologyPullback θ₁ n) :=
  boundedCohomologyMap_comp θ₂ θ₁ (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) n

private lemma boundedCohomologyPullback_innerConj_eq_id {G : Type*} [Group G] (g : G) (n : ℕ) :
    boundedCohomologyPullback (MulAut.conj g⁻¹).toMonoidHom n = LinearMap.id := by
  refine LinearMap.ext fun α ↦ ?_
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ G ℝ) n α
  rw [boundedCohomologyPullback_boundedCohomologyπ_eq, LinearMap.id_apply,
    boundedCohomologyπ_eq_iff, coe_boundedCocyclesPullback_apply]
  cases n with
  | zero =>
    rw [boundedCoboundaries_zero, Submodule.mem_bot]; ext x
    simp only [lp.coeFn_sub, Pi.sub_apply, boundedCochainMap_apply,
      ContinuousLinearMap.id_apply, lp.coeFn_zero, Pi.zero_apply]
    rw [Subsingleton.elim ((MulAut.conj g⁻¹).toMonoidHom ∘ x) x, sub_self]
  | succ m =>
    rw [mem_boundedCoboundaries_succ_iff]
    let f : (Fin (m + 2) → G) → ℝ := inhomToHomFun (z.1 : (Fin (m + 1) → G) → ℝ)
    let r : G → G := fun x ↦ x * g
    let bHom : (Fin (m + 1) → G) → ℝ := homPrism r m f
    have hbInv : ∀ (a : G) (v : Fin (m + 1) → G), bHom (fun i ↦ a * v i) = bHom v := fun a v ↦
      Finset.sum_congr rfl fun j _ ↦ congrArg _ <| by
        rw [show mapPrismTuple r m j (fun i ↦ a * v i) = fun i ↦ a * mapPrismTuple r m j v i from
          funext fun i ↦ by dsimp only [mapPrismTuple, r]; split_ifs <;> simp [mul_assoc]]
        exact inhomToHomFun_left_inv _ a _
    let b : ℓ^∞(Fin m → G, ℝ) := BoundedCochain.ofBound (homToInhomFun bHom) ((m + 1 : ℝ) * ‖z.1‖)
      (mul_nonneg (by positivity) (norm_nonneg z.1))
      (fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_homPrism_le r m (abs_inhomToHomFun_le z.1) _)
    refine ⟨b, ?_⟩; ext x
    have hdf : homD f = 0 := by
      rw [homD_inhomToHomFun, mem_boundedCocycles_iff.mp z.2]; funext v; simp [inhomToHomFun]
    have hprism := homPrism_succ_homD_add_homD_homPrism r m f (partialProdTuple x)
    rw [hdf, show homPrism r (m + 1) (0 : (Fin (m + 3) → G) → ℝ) (partialProdTuple x) = 0 by
      simp [homPrism], zero_add] at hprism
    rw [← homToInhomFun_homD_eq_boundedD hbInv b rfl x, lp.coeFn_sub, Pi.sub_apply]
    change homD bHom (partialProdTuple x) = _; rw [hprism]
    have hfr : f (r ∘ partialProdTuple x) = (boundedCochainMap (MulAut.conj g⁻¹).toMonoidHom
        (ContinuousLinearMap.id ℝ ℝ) (m + 1) z.1) x := by
      have hconj : inhomToHomFun (boundedCochainMap (MulAut.conj g⁻¹).toMonoidHom
          (ContinuousLinearMap.id ℝ ℝ) (m + 1) z.1 : (Fin (m + 1) → G) → ℝ)
          (partialProdTuple x) = f (r ∘ partialProdTuple x) := by
        rw [show (boundedCochainMap (MulAut.conj g⁻¹).toMonoidHom (ContinuousLinearMap.id ℝ ℝ)
          (m + 1) z.1 : (Fin (m + 1) → G) → ℝ) = fun h ↦ z.1 ((MulAut.conj g⁻¹).toMonoidHom ∘ h)
            from rfl, inhomToHomFun_comp_monoidHom,
          show ((MulAut.conj g⁻¹).toMonoidHom ∘ partialProdTuple x) =
            fun i ↦ g⁻¹ * (r ∘ partialProdTuple x) i from funext fun i ↦ by simp [r, mul_assoc]]
        exact inhomToHomFun_left_inv _ g⁻¹ _
      exact hconj.symm.trans (congrFun (homToInhomFun_inhomToHomFun _) x)
    rw [hfr, show f (partialProdTuple x) = z.1 x from congrFun (homToInhomFun_inhomToHomFun _) x]

end HomogeneousCochains

/-! ### 1. Conjugation Action on `HQM(N)`, `H_b^n(N; ℝ)`, and `H^n(N, ℝ)` -/

section RestrictionOnly

variable {G : Type} [Group G] (N : Subgroup G)

/-- Pullback along `N.subtype : N →* G` in bounded cohomology `H_b^n(G; ℝ) →ₗ[ℝ] H_b^n(N; ℝ)`. -/
noncomputable def boundedCohomologyRestriction (n : ℕ) :
    BoundedCohomology (Representation.trivial ℝ G ℝ) n →ₗ[ℝ]
      BoundedCohomology (Representation.trivial ℝ N ℝ) n := boundedCohomologyPullback N.subtype n

/-- Definitional unfolding of `boundedCohomologyRestriction`. -/
theorem boundedCohomologyRestriction_def (n : ℕ) :
    boundedCohomologyRestriction N n = boundedCohomologyPullback N.subtype n := rfl

end RestrictionOnly

section ConjugationAction

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

/-- `G`-conjugation action on homogeneous quasimorphisms of `N`: `φ ↦ φ ∘ normalConjHom N g`. -/
def hqmConjAction (g : G) :
    Group.homogeneousQuasimorphismSubmodule N →ₗ[ℝ] Group.homogeneousQuasimorphismSubmodule N where
  toFun φ := ⟨φ.1 ∘ normalConjHom N g, φ.2.comp_monoidHom (normalConjHom N g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `hqmConjAction`. -/
theorem hqmConjAction_def (g : G) (φ : Group.homogeneousQuasimorphismSubmodule N) :
    hqmConjAction N g φ = ⟨φ.1 ∘ normalConjHom N g, φ.2.comp_monoidHom (normalConjHom N g)⟩ := rfl

/-- Pointwise evaluation of `hqmConjAction N g φ` at `x : N`. -/
@[simp, grind =] theorem coe_hqmConjAction_apply (g : G)
    (φ : Group.homogeneousQuasimorphismSubmodule N) (x : N) :
    (hqmConjAction N g φ : N → ℝ) x = φ.1 (normalConjHom N g x) := rfl

/-- Submodule `HQM(N)^G` of `G`-conjugation-invariant homogeneous quasimorphisms on `N`. -/
def conjInvariantHQM : Submodule ℝ (Group.homogeneousQuasimorphismSubmodule N) where
  carrier := {φ | ∀ (g : G) (x : N), φ.1 (normalConjHom N g x) = φ.1 x}
  add_mem' hφ hψ g x := congrArg₂ (· + ·) (hφ g x) (hψ g x)
  zero_mem' _ _ := rfl
  smul_mem' c _ hφ g x := congrArg (c * ·) (hφ g x)

/-- Definitional unfolding of `conjInvariantHQM`. -/
theorem conjInvariantHQM_def :
    (conjInvariantHQM N : Set (Group.homogeneousQuasimorphismSubmodule N)) =
      {φ | ∀ (g : G) (x : N), φ.1 (normalConjHom N g x) = φ.1 x} := rfl

/-- Membership characterization of `conjInvariantHQM N`. -/
@[simp, grind =] theorem mem_conjInvariantHQM_iff {φ : Group.homogeneousQuasimorphismSubmodule N} :
    φ ∈ conjInvariantHQM N ↔ ∀ (g : G) (x : N), φ.1 (normalConjHom N g x) = φ.1 x := Iff.rfl

/-- Equivalent form of membership in `conjInvariantHQM N` using `hqmConjAction`. -/
theorem mem_conjInvariantHQM_iff_hqmConjAction {φ : Group.homogeneousQuasimorphismSubmodule N} :
    φ ∈ conjInvariantHQM N ↔ ∀ g : G, hqmConjAction N g φ = φ :=
  ⟨fun h g ↦ Subtype.ext (funext (h g)), fun h g x ↦ congrFun (congrArg Subtype.val (h g)) x⟩

/-- `ℝ`-linear restriction map `HQM(G) →ₗ[ℝ] HQM(N)^G`. -/
def hqmRestrictionMap : Group.homogeneousQuasimorphismSubmodule G →ₗ[ℝ] conjInvariantHQM N where
  toFun φ := ⟨⟨φ.1 ∘ N.subtype, φ.2.comp_monoidHom N.subtype⟩, fun g x ↦ by
    simp only [Function.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply]
    simpa [inv_inv] using φ.2.map_conj g⁻¹ (x : G)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `hqmRestrictionMap`. -/
theorem hqmRestrictionMap_def (φ : Group.homogeneousQuasimorphismSubmodule G) :
    (hqmRestrictionMap N φ).1 = ⟨φ.1 ∘ N.subtype, φ.2.comp_monoidHom N.subtype⟩ := rfl

/-- Pointwise evaluation of `hqmRestrictionMap N φ` at `x : N`. -/
@[simp, grind =] theorem coe_hqmRestrictionMap_apply
    (φ : Group.homogeneousQuasimorphismSubmodule G) (x : N) :
    ((hqmRestrictionMap N φ).1 : N → ℝ) x = φ.1 x := rfl

/-- Conjugation endomorphism on `H_b^n(N; ℝ)` induced by `normalConjHom N g`. -/
noncomputable def boundedCohomologyConjAct (g : G) (n : ℕ) :
    BoundedCohomology (Representation.trivial ℝ N ℝ) n →ₗ[ℝ]
      BoundedCohomology (Representation.trivial ℝ N ℝ) n :=
  boundedCohomologyPullback (normalConjHom N g) n

/-- Definitional unfolding of `boundedCohomologyConjAct`. -/
theorem boundedCohomologyConjAct_def (g : G) (n : ℕ) :
    boundedCohomologyConjAct N g n = boundedCohomologyPullback (normalConjHom N g) n := rfl

/-- Conjugation by `1 : G` acts as the identity on `H_b^n(N; ℝ)`. -/
@[simp] theorem boundedCohomologyConjAct_one (n : ℕ) :
    boundedCohomologyConjAct N 1 n = LinearMap.id := by
  rw [boundedCohomologyConjAct_def, normalConjHom_one]
  exact boundedCohomologyMap_id (Representation.trivial ℝ N ℝ) n

/-- Left-action composition law for `boundedCohomologyConjAct`. -/
theorem boundedCohomologyConjAct_mul (g h : G) (n : ℕ) :
    boundedCohomologyConjAct N (g * h) n =
      (boundedCohomologyConjAct N g n).comp (boundedCohomologyConjAct N h n) := by
  rw [boundedCohomologyConjAct_def, boundedCohomologyConjAct_def, boundedCohomologyConjAct_def,
    normalConjHom_mul, boundedCohomologyPullback_comp]

/-- Submodule `H_b^n(N; ℝ)^G` of `G`-conjugation-invariant classes in `H_b^n(N; ℝ)`. -/
noncomputable def boundedCohomologyConjInvariants (n : ℕ) :
    Submodule ℝ (BoundedCohomology (Representation.trivial ℝ N ℝ) n) where
  carrier := {α | ∀ g : G, boundedCohomologyConjAct N g n α = α}
  add_mem' hα hβ g := by rw [map_add, hα g, hβ g]
  zero_mem' _ := map_zero _
  smul_mem' _ _ hα g := by rw [map_smul, hα g]

/-- Definitional unfolding of `boundedCohomologyConjInvariants`. -/
theorem boundedCohomologyConjInvariants_def (n : ℕ) :
    (boundedCohomologyConjInvariants N n :
      Set (BoundedCohomology (Representation.trivial ℝ N ℝ) n)) =
        {α | ∀ g : G, boundedCohomologyConjAct N g n α = α} := rfl

/-- Membership characterization of `boundedCohomologyConjInvariants N n`. -/
@[simp, grind =] theorem mem_boundedCohomologyConjInvariants_iff {n : ℕ}
    {α : BoundedCohomology (Representation.trivial ℝ N ℝ) n} :
    α ∈ boundedCohomologyConjInvariants N n ↔ ∀ g : G, boundedCohomologyConjAct N g n α = α :=
  Iff.rfl

/-- Every restricted bounded cohomology class from `G` is `G`-conjugation-invariant on `N`. -/
theorem boundedCohomologyRestriction_mem_conjInvariants (n : ℕ)
    (α : BoundedCohomology (Representation.trivial ℝ G ℝ) n) :
    boundedCohomologyRestriction N n α ∈ boundedCohomologyConjInvariants N n := fun g ↦ by
  rw [boundedCohomologyConjAct_def, boundedCohomologyRestriction_def,
    ← LinearMap.comp_apply, ← boundedCohomologyPullback_comp, subtype_comp_normalConjHom N g,
    boundedCohomologyPullback_comp, boundedCohomologyPullback_innerConj_eq_id g n,
    LinearMap.comp_id]

/-- Restriction map `H_b^n(G; ℝ) →ₗ[ℝ] H_b^n(N; ℝ)^G` landing in `G`-conjugation invariants. -/
noncomputable def boundedCohomologyRestrictionToConjInvariants (n : ℕ) :
    BoundedCohomology (Representation.trivial ℝ G ℝ) n →ₗ[ℝ] boundedCohomologyConjInvariants N n :=
  (boundedCohomologyRestriction N n).codRestrict (boundedCohomologyConjInvariants N n)
    (boundedCohomologyRestriction_mem_conjInvariants N n)

/-- Definitional unfolding of `boundedCohomologyRestrictionToConjInvariants`. -/
theorem boundedCohomologyRestrictionToConjInvariants_def (n : ℕ) :
    boundedCohomologyRestrictionToConjInvariants N n =
      (boundedCohomologyRestriction N n).codRestrict (boundedCohomologyConjInvariants N n)
        (boundedCohomologyRestriction_mem_conjInvariants N n) := rfl

/-- Coercing `boundedCohomologyRestrictionToConjInvariants N n α` recovers
`boundedCohomologyRestriction N n α`. -/
@[simp, grind =] theorem coe_boundedCohomologyRestrictionToConjInvariants_apply (n : ℕ)
    (α : BoundedCohomology (Representation.trivial ℝ G ℝ) n) :
    (boundedCohomologyRestrictionToConjInvariants N n α :
      BoundedCohomology (Representation.trivial ℝ N ℝ) n) = boundedCohomologyRestriction N n α :=
  rfl

/-- Functoriality of `hqmDefectMap` under any group homomorphism `θ : H →* K`. -/
theorem hqmDefectMap_comp_monoidHom {H K : Type*} [Group H] [Group K] (θ : H →* K)
    (φ : Group.homogeneousQuasimorphismSubmodule K) :
    boundedCohomologyPullback θ 2 (hqmDefectMap K φ) =
      hqmDefectMap H ⟨φ.1 ∘ θ, φ.2.comp_monoidHom θ⟩ := by
  rw [hqmDefectMap_apply, hqmDefectMap_apply, quasimorphismDefectMap_apply,
    quasimorphismDefectMap_apply, boundedCohomologyPullback_boundedCohomologyπ_eq]
  congr 1; apply Subtype.ext; ext g
  rw [coe_boundedCocyclesPullback_apply, boundedCochainMap_apply, ContinuousLinearMap.id_apply]
  simp [quasimorphismCoboundary_apply, map_mul]

/-- `hqmDefectMap N` is `G`-equivariant for `hqmConjAction` and `boundedCohomologyConjAct`. -/
theorem boundedCohomologyConjAct_hqmDefectMap (g : G)
    (φ : Group.homogeneousQuasimorphismSubmodule N) :
    boundedCohomologyConjAct N g 2 (hqmDefectMap N φ) = hqmDefectMap N (hqmConjAction N g φ) :=
  hqmDefectMap_comp_monoidHom (normalConjHom N g) φ

/-- `hqmDefectMap` commutes with restriction from `G` to `N`. -/
theorem boundedCohomologyRestriction_hqmDefectMap (φ : Group.homogeneousQuasimorphismSubmodule G) :
    boundedCohomologyRestriction N 2 (hqmDefectMap G φ) =
      hqmDefectMap N (hqmRestrictionMap N φ).1 := hqmDefectMap_comp_monoidHom N.subtype φ

/-- `ℝ`-linear defect map `HQM(N)^G →ₗ[ℝ] H_b^2(N; ℝ)^G`. -/
noncomputable def hqmDefectMapConjInvariants :
    conjInvariantHQM N →ₗ[ℝ] boundedCohomologyConjInvariants N 2 :=
  ((hqmDefectMap N).comp (conjInvariantHQM N).subtype).codRestrict
    (boundedCohomologyConjInvariants N 2) fun φ g ↦ by
      rw [LinearMap.comp_apply, Submodule.coe_subtype, boundedCohomologyConjAct_hqmDefectMap]
      congr 1; exact (mem_conjInvariantHQM_iff_hqmConjAction N).mp φ.2 g

/-- Definitional unfolding of `hqmDefectMapConjInvariants`. -/
theorem hqmDefectMapConjInvariants_def (φ : conjInvariantHQM N) :
    (hqmDefectMapConjInvariants N φ).1 = hqmDefectMap N φ.1 := rfl

/-- Coercing `hqmDefectMapConjInvariants N φ` to `H_b^2(N; ℝ)` recovers `hqmDefectMap N φ.1`. -/
@[simp, grind =] theorem coe_hqmDefectMapConjInvariants_apply (φ : conjInvariantHQM N) :
    (hqmDefectMapConjInvariants N φ : BoundedCohomology (Representation.trivial ℝ N ℝ) 2) =
      hqmDefectMap N φ.1 := rfl

/-- Naturality of `hqmDefectMap` under restriction `G → N` on conjugation invariants. -/
theorem boundedCohomologyRestrictionToConjInvariants_hqmDefectMap
    (φ : Group.homogeneousQuasimorphismSubmodule G) :
    boundedCohomologyRestrictionToConjInvariants N 2 (hqmDefectMap G φ) =
      hqmDefectMapConjInvariants N (hqmRestrictionMap N φ) :=
  Subtype.ext (boundedCohomologyRestriction_hqmDefectMap N φ)

/-- Naturality of `comparisonMap` with respect to any group homomorphism `θ : H →* K`. -/
theorem comparisonMap_boundedCohomologyPullback {H K : Type} [Group H] [Group K] (θ : H →* K)
    (n : ℕ) (α : BoundedCohomology (Representation.trivial ℝ K ℝ) n) :
    comparisonMap (Representation.trivial ℝ H ℝ) n (boundedCohomologyPullback θ n α) =
      (groupCohomology.map θ (Rep.ofHom ⟨LinearMap.id, fun _ ↦ by ext; simp⟩ :
        Rep.res θ (Rep.trivial ℝ K ℝ) ⟶ Rep.trivial ℝ H ℝ) n).hom
        (comparisonMap (Representation.trivial ℝ K ℝ) n α) := by
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ K ℝ) n α
  rw [boundedCohomologyPullback_boundedCohomologyπ_eq, comparisonMap_boundedCohomologyπ,
    comparisonMap_boundedCohomologyπ]
  let φ : Rep.res θ (Rep.trivial ℝ K ℝ) ⟶ Rep.trivial ℝ H ℝ :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ by ext; simp⟩
  have hπ := congrArg (fun f ↦ f.hom (boundedCocyclesToCocycles (Representation.trivial ℝ K ℝ) n z))
    (groupCohomology.π_map (f := θ) (φ := φ) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
  refine Eq.trans ?_ hπ.symm; congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles (Rep.trivial ℝ H ℝ) n)).mp inferInstance
  have hi := congrArg (fun f ↦ f.hom
      (boundedCocyclesToCocycles (Representation.trivial ℝ K ℝ) n z))
    (HomologicalComplex.cyclesMap_i (cochainsMap θ φ) n)
  rw [iCocycles_boundedCocyclesToCocycles,
    show (iCocycles (Rep.trivial ℝ H ℝ) n).hom ((cocyclesMap θ φ n).hom _) =
      ((cochainsMap θ φ).f n).hom ((iCocycles (Rep.trivial ℝ K ℝ) n).hom _) from hi,
    iCocycles_boundedCocyclesToCocycles]; rfl

/-- `comparisonMap` commutes with conjugation on `H_b^n(N; ℝ)` and `H^n(N, ℝ)`. -/
theorem comparisonMap_boundedCohomologyConjAct (g : G) (n : ℕ)
    (α : BoundedCohomology (Representation.trivial ℝ N ℝ) n) :
    comparisonMap (Representation.trivial ℝ N ℝ) n (boundedCohomologyConjAct N g n α) =
      (conjActMap (Rep.trivial ℝ G ℝ) N g n).hom
        (comparisonMap (Representation.trivial ℝ N ℝ) n α) := by
  have h := comparisonMap_boundedCohomologyPullback (normalConjHom N g) n α
  have hmap : groupCohomology.map (normalConjHom N g)
      (Rep.ofHom ⟨LinearMap.id, fun _ ↦ by ext; simp⟩ :
        Rep.res (normalConjHom N g) (Rep.trivial ℝ N ℝ) ⟶ Rep.trivial ℝ N ℝ) n =
      conjActMap (Rep.trivial ℝ G ℝ) N g n := by
    rw [conjActMap_def]; refine groupCohomology.map_congr rfl ?_ n
    exact LinearMap.ext fun a ↦ (normalConjResHom_hom_apply (Rep.trivial ℝ G ℝ) N g a).symm
  exact h.trans (congrArg (fun f ↦ f.hom (comparisonMap (Representation.trivial ℝ N ℝ) n α)) hmap)

/-- `ℝ`-linear comparison map `H_b^n(N; ℝ)^G →ₗ[ℝ] H^n(N, ℝ)^G`. -/
noncomputable def comparisonMapConjInvariants (n : ℕ) :
    boundedCohomologyConjInvariants N n →ₗ[ℝ] conjInvariants (Rep.trivial ℝ G ℝ) N n where
  toFun α :=
    ⟨(comparisonMap (Representation.trivial ℝ N ℝ) n α.1 :
        groupCohomology (Rep.res N.subtype (Rep.trivial ℝ G ℝ)) n),
      (mem_conjInvariants_iff (Rep.trivial ℝ G ℝ) N n _).mpr fun g ↦ by
        rw [← comparisonMap_boundedCohomologyConjAct N g n α.1,
          (mem_boundedCohomologyConjInvariants_iff N).mp α.2 g]⟩
  map_add' α β := Subtype.ext (map_add _ α.1 β.1)
  map_smul' r α := Subtype.ext (map_smul _ r α.1)

/-- Definitional unfolding of `comparisonMapConjInvariants`. -/
theorem comparisonMapConjInvariants_def (n : ℕ) (α : boundedCohomologyConjInvariants N n) :
    (comparisonMapConjInvariants N n α).1 =
      (comparisonMap (Representation.trivial ℝ N ℝ) n α.1 :
        groupCohomology (Rep.res N.subtype (Rep.trivial ℝ G ℝ)) n) := rfl

/-- Coercing `comparisonMapConjInvariants N n α` to `H^n(N, ℝ)` recovers
`comparisonMap (Representation.trivial ℝ N ℝ) n α.1`. -/
@[simp, grind =] theorem coe_comparisonMapConjInvariants_apply (n : ℕ)
    (α : boundedCohomologyConjInvariants N n) :
    (comparisonMapConjInvariants N n α :
        groupCohomology (Rep.res N.subtype (Rep.trivial ℝ G ℝ)) n) =
      comparisonMap (Representation.trivial ℝ N ℝ) n α.1 := rfl

end ConjugationAction

/-! ### 2. Conjugation-Invariant Exact Sequence in Degree Two -/

section InvariantDefectSequence

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

/-- Kernel of `hqmDefectMapConjInvariants N`: a `G`-invariant homogeneous quasimorphism on `N`
maps to `0` in `H_b^2(N; ℝ)^G` iff it is an additive homomorphism `N → ℝ`. -/
theorem ker_hqmDefectMapConjInvariants (φ : conjInvariantHQM N) :
    φ ∈ LinearMap.ker (hqmDefectMapConjInvariants N) ↔
      ∀ x y : N, φ.1.1 (x * y) = φ.1.1 x + φ.1.1 y := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_hqmDefectMapConjInvariants_apply,
    ZeroMemClass.coe_zero, ← LinearMap.mem_ker, ← range_addHomToHQM_eq_ker_hqmDefectMap,
    LinearMap.mem_range]
  refine ⟨fun ⟨ψ, hψ⟩ x y ↦ ?_, fun hmul ↦ ⟨Group.addMonoidHomOfMapMul φ.1.1 hmul, Subtype.ext rfl⟩⟩
  have hval : ∀ z : N, φ.1.1 z = ψ (Additive.ofMul z) :=
    fun z ↦ (congrFun (congrArg Subtype.val hψ) z).symm
  rw [hval (x * y), hval x, hval y, ofMul_mul, map_add]

/-- When `Hom(N, ℝ) = 0`, `hqmDefectMapConjInvariants N` is injective. -/
theorem hqmDefectMapConjInvariants_injective_of_subsingleton_addHom
    (hN : Subsingleton (Additive N →+ ℝ)) : Function.Injective (hqmDefectMapConjInvariants N) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  let ψ : Additive N →+ ℝ :=
    Group.addMonoidHomOfMapMul φ.1.1 ((ker_hqmDefectMapConjInvariants N φ).mp hφ)
  ext x; exact (congrFun (congrArg DFunLike.coe (hN.elim ψ 0)) (Additive.ofMul x) : φ.1.1 x = 0)

/-- The image of `hqmDefectMapConjInvariants N` lies in `ker(comp^2)`. -/
theorem range_hqmDefectMapConjInvariants_le_ker_comparisonMap (φ : conjInvariantHQM N) :
    comparisonMap (Representation.trivial ℝ N ℝ) 2 (hqmDefectMapConjInvariants N φ).1 = 0 :=
  comparisonMap_hqmDefectMap N φ.1

/-- Sharp conjugation-invariant exactness at `H_b^2(N; ℝ)^G`: if every `1`-cocycle
`G → (Additive N →+ ℝ)` (with the conjugation action) is a coboundary, then
`range(hqmDefectMapConjInvariants N) = ker(comparisonMap _ 2 ∘ subtype)`. -/
theorem range_hqmDefectMapConjInvariants_eq_ker_comparisonMap_of_vanishing_H1
    (hH1 : ∀ c : G → (Additive N →+ ℝ),
      (∀ g h : G, ∀ x : N, c (g * h) (Additive.ofMul x) =
        c h (Additive.ofMul (normalConjHom N g x)) + c g (Additive.ofMul x)) →
      ∃ ψ : Additive N →+ ℝ, ∀ (g : G) (x : N),
        c g (Additive.ofMul x) = ψ (Additive.ofMul (normalConjHom N g x)) - ψ (Additive.ofMul x))
    (α : boundedCohomologyConjInvariants N 2) :
    comparisonMap (Representation.trivial ℝ N ℝ) 2 α.1 = 0 ↔
      ∃ φ : conjInvariantHQM N, hqmDefectMapConjInvariants N φ = α := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨φ, hφ⟩ ↦ hφ ▸ comparisonMap_hqmDefectMap N φ.1⟩
  have hmem : α.1 ∈ LinearMap.range (hqmDefectMap N) := by
    rw [range_hqmDefectMap_eq_ker_comparisonMap N]; exact hcomp
  rcases hmem with ⟨φ₀, hφ₀⟩
  have hdiff : ∀ g : G, ∃ ψ : Additive N →+ ℝ, addHomToHQM N ψ = hqmConjAction N g φ₀ - φ₀ :=
    fun g ↦ by
      rw [← LinearMap.mem_range, range_addHomToHQM_eq_ker_hqmDefectMap, LinearMap.mem_ker,
        map_sub, ← boundedCohomologyConjAct_hqmDefectMap, hφ₀,
        (mem_boundedCohomologyConjInvariants_iff N).mp α.2 g, sub_self]
  choose c hc using hdiff
  have hcocycle : ∀ (g h : G) (x : N), c (g * h) (Additive.ofMul x) =
      c h (Additive.ofMul (normalConjHom N g x)) + c g (Additive.ofMul x) := fun g h x ↦ by
    have hgh := congrFun (congrArg Subtype.val (hc (g * h))) x
    have hg := congrFun (congrArg Subtype.val (hc g)) x
    have hh := congrFun (congrArg Subtype.val (hc h)) (normalConjHom N g x)
    simp only [coe_addHomToHQM_apply, Submodule.coe_sub, Pi.sub_apply,
      coe_hqmConjAction_apply] at hgh hg hh
    rw [normalConjHom_mul, MonoidHom.comp_apply] at hgh; linarith
  obtain ⟨ψ, hψ⟩ := hH1 c hcocycle
  let φ₁ : Group.homogeneousQuasimorphismSubmodule N := φ₀ - addHomToHQM N ψ
  have hφ₁_inv : φ₁ ∈ conjInvariantHQM N := fun g x ↦ by
    have hcg := congrFun (congrArg Subtype.val (hc g)) x
    simp only [coe_addHomToHQM_apply, Submodule.coe_sub, Pi.sub_apply,
      coe_hqmConjAction_apply] at hcg
    have hψg := hψ g x
    change φ₀.1 (normalConjHom N g x) - ψ (Additive.ofMul (normalConjHom N g x)) =
      φ₀.1 x - ψ (Additive.ofMul x); linarith
  refine ⟨⟨φ₁, hφ₁_inv⟩, Subtype.ext ?_⟩
  change hqmDefectMap N (φ₀ - addHomToHQM N ψ) = α.1
  rw [map_sub, hqmDefectMap_addHomToHQM, sub_zero, hφ₀]

/-- Conjugation-invariant exactness at `H_b^2(N; ℝ)^G` when `Subsingleton (Additive N →+ ℝ)`. -/
theorem range_hqmDefectMapConjInvariants_eq_ker_comparisonMap_of_subsingleton_addHom
    (hN : Subsingleton (Additive N →+ ℝ)) (α : boundedCohomologyConjInvariants N 2) :
    comparisonMap (Representation.trivial ℝ N ℝ) 2 α.1 = 0 ↔
      ∃ φ : conjInvariantHQM N, hqmDefectMapConjInvariants N φ = α :=
  range_hqmDefectMapConjInvariants_eq_ker_comparisonMap_of_vanishing_H1 N
    (fun c _ ↦ ⟨0, fun g _ ↦ by have hc0 : c g = 0 := hN.elim (c g) 0; simp [hc0]⟩) α

end InvariantDefectSequence

/-! ### 3. Gromov's Amenable-Quotient Theorem -/

section AmenableQuotient

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

private noncomputable def normalizedSection (q : G ⧸ N) : G := by
  classical exact if q = 1 then 1 else Quotient.out q

private lemma mk_normalizedSection (q : G ⧸ N) : ((normalizedSection N q : G) : G ⧸ N) = q := by
  classical
  dsimp only [normalizedSection]; split_ifs with hq
  · rw [hq, QuotientGroup.mk_one]
  · exact Quotient.out_eq' q

private noncomputable def normalRetract (g : G) : N :=
  ⟨g * (normalizedSection N (g : G ⧸ N))⁻¹, by
    have hmem : (normalizedSection N (g : G ⧸ N))⁻¹ * g ∈ N :=
      QuotientGroup.eq.mp (mk_normalizedSection N (g : G ⧸ N))
    simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ hmem
      (normalizedSection N (g : G ⧸ N))⟩

private lemma normalRetract_mul_left (x : N) (g : G) :
    normalRetract N ((x : G) * g) = x * normalRetract N g := Subtype.ext <| by
  have hmk : (((x : G) * g : G) : G ⧸ N) = (g : G ⧸ N) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (x : G)).mpr x.2, one_mul]
  simp only [normalRetract, Subgroup.coe_mul, hmk, mul_assoc]

private lemma normalRetract_coe (x : N) : normalRetract N (x : G) = x := Subtype.ext <| by
  classical simp [normalRetract, (QuotientGroup.eq_one_iff (x : G)).mpr x.2, normalizedSection]

private noncomputable def quotFunToUCB [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    (F : G ⧸ N → ℝ) (C : ℝ) (hF : ∀ q, |F q| ≤ C) : TauCeti.UCB (G ⧸ N) :=
  (TauCeti.UCB.discreteAlgEquiv (G ⧸ N)).symm
    (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete F C
      (fun q ↦ by rw [Real.norm_eq_abs]; exact hF q))

private lemma quotFunToUCB_apply [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    (F : G ⧸ N → ℝ) (C : ℝ) (hF : ∀ q, |F q| ≤ C) (q : G ⧸ N) :
    (quotFunToUCB N F C hF : (G ⧸ N) →ᵇ ℝ) q = F q := by
  rw [quotFunToUCB, TauCeti.UCB.coe_discreteAlgEquiv_symm]; rfl

private lemma abs_mean_quotFunToUCB_le [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    (m : TauCeti.Mean (G ⧸ N)) (F : G ⧸ N → ℝ) (C : ℝ) (hC : 0 ≤ C) (hF : ∀ q, |F q| ≤ C) :
    |m (quotFunToUCB N F C hF)| ≤ C := by
  refine (m.abs_apply_le_norm _).trans ?_
  rw [← (TauCeti.UCB.discreteLinearIsometryEquiv (G ⧸ N)).norm_map,
    TauCeti.UCB.discreteLinearIsometryEquiv_apply, quotFunToUCB,
    TauCeti.UCB.coe_discreteAlgEquiv_symm]
  exact (BoundedContinuousFunction.norm_le hC).mpr fun q ↦ by rw [Real.norm_eq_abs]; exact hF q

private noncomputable def homAverage [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    (m : TauCeti.Mean (G ⧸ N)) {n : ℕ} (f : (Fin (n + 1) → G) → ℝ) (C : ℝ)
    (hf : ∀ v, |f v| ≤ C) (v : Fin (n + 1) → G) : ℝ :=
  m (quotFunToUCB N (fun q ↦ f (fun i ↦ (normalizedSection N q)⁻¹ * v i)) C (fun _ ↦ hf _))

private lemma homAverage_left_inv [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    {m : TauCeti.Mean (G ⧸ N)} (hm : m.IsLeftInvariant) {n : ℕ} {f : (Fin (n + 1) → G) → ℝ}
    (hfN : ∀ (x : N) (v : Fin (n + 1) → G), f (fun i ↦ (x : G) * v i) = f v)
    {C : ℝ} (hf : ∀ v, |f v| ≤ C) (g : G) (v : Fin (n + 1) → G) :
    homAverage N m f C hf (fun i ↦ g * v i) = homAverage N m f C hf v := by
  let u := quotFunToUCB N (fun q ↦ f (fun i ↦ (normalizedSection N q)⁻¹ * v i)) C (fun _ ↦ hf _)
  have htrans : quotFunToUCB N (fun q ↦ f (fun i ↦ (normalizedSection N q)⁻¹ * (g * v i))) C
      (fun _ ↦ hf _) = TauCeti.UCB.leftTranslation (g : G ⧸ N) u := TauCeti.UCB.ext fun q ↦ by
    rw [quotFunToUCB_apply, TauCeti.UCB.leftTranslation_apply, quotFunToUCB_apply]
    let x : N := ⟨(normalizedSection N q)⁻¹ * g * normalizedSection N ((g : G ⧸ N)⁻¹ * q), by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, mk_normalizedSection N q, mk_normalizedSection N]; group⟩
    rw [show (fun i ↦ (normalizedSection N q)⁻¹ * (g * v i)) =
      fun i ↦ (x : G) * ((normalizedSection N ((g : G ⧸ N)⁻¹ * q))⁻¹ * v i) from
        funext fun i ↦ by dsimp only [x]; group, hfN x]
  dsimp only [homAverage]; rw [htrans, hm.apply_leftTranslation]

private lemma homAverage_of_left_inv [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    (m : TauCeti.Mean (G ⧸ N)) {n : ℕ} {f : (Fin (n + 1) → G) → ℝ}
    (hfG : ∀ (g : G) (v : Fin (n + 1) → G), f (fun i ↦ g * v i) = f v)
    {C : ℝ} (hf : ∀ v, |f v| ≤ C) (v : Fin (n + 1) → G) : homAverage N m f C hf v = f v := by
  dsimp only [homAverage]
  rw [show quotFunToUCB N (fun q ↦ f (fun i ↦ (normalizedSection N q)⁻¹ * v i)) C (fun _ ↦ hf _) =
      algebraMap ℝ (TauCeti.UCB (G ⧸ N)) (f v) from TauCeti.UCB.ext fun q ↦ by
        rw [quotFunToUCB_apply, ← TauCeti.Mean.eval_apply q, TauCeti.Mean.map_algebraMap, hfG],
    m.map_algebraMap]

private lemma homD_homAverage [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    (m : TauCeti.Mean (G ⧸ N)) {n : ℕ} {f : (Fin (n + 1) → G) → ℝ} {C : ℝ} (hf : ∀ v, |f v| ≤ C)
    {D : ℝ} (hdf : ∀ v, |homD f v| ≤ D) (v : Fin (n + 2) → G) :
    homD (homAverage N m f C hf) v = homAverage N m (homD f) D hdf v := by
  change (∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val *
      m (quotFunToUCB N (fun q ↦ f (fun j ↦ (normalizedSection N q)⁻¹ * (v ∘ i.succAbove) j)) C
        (fun _ ↦ hf _))) =
    m (quotFunToUCB N (fun q ↦ homD f (fun j ↦ (normalizedSection N q)⁻¹ * v j)) D (fun _ ↦ hdf _))
  rw [show (∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val *
        m (quotFunToUCB N (fun q ↦ f (fun j ↦ (normalizedSection N q)⁻¹ * (v ∘ i.succAbove) j)) C
          (fun _ ↦ hf _))) =
      m (∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val •
        quotFunToUCB N (fun q ↦ f (fun j ↦ (normalizedSection N q)⁻¹ * (v ∘ i.succAbove) j)) C
          (fun _ ↦ hf _)) by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]]
  congr 1; apply TauCeti.UCB.ext; intro q
  rw [quotFunToUCB_apply, ← TauCeti.Mean.eval_apply q, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, TauCeti.Mean.eval_apply, quotFunToUCB_apply]; rfl

/-- **Gromov's amenable-quotient injectivity theorem (all degrees)**: if `N ◁ G` and `G ⧸ N` is a
discrete amenable group, then restriction `H_b^n(G; ℝ) → H_b^n(N; ℝ)` is injective in every degree
`n : ℕ`. -/
theorem boundedCohomologyMap_subtype_injective_of_amenable_quotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] (n : ℕ) :
    Function.Injective (boundedCohomologyRestriction N n) := by
  rw [injective_iff_map_eq_zero]; intro α hα
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ G ℝ) n α
  rw [boundedCohomologyRestriction_def, boundedCohomologyPullback_boundedCohomologyπ_eq,
    boundedCohomologyπ_eq_zero_iff, coe_boundedCocyclesPullback_apply] at hα
  rw [boundedCohomologyπ_eq_zero_iff]
  cases n with
  | zero =>
    rw [boundedCoboundaries_zero, Submodule.mem_bot] at hα ⊢; ext g
    have h0 := congrArg (fun c : ℓ^∞(Fin 0 → N, ℝ) ↦ c ![]) hα
    simp only [boundedCochainMap_apply, ContinuousLinearMap.id_apply, lp.coeFn_zero,
      Pi.zero_apply] at h0
    rw [lp.coeFn_zero, Pi.zero_apply, Subsingleton.elim g (N.subtype ∘ (![] : Fin 0 → N))]
    exact h0
  | succ m =>
    rw [mem_boundedCoboundaries_succ_iff] at hα ⊢; rcases hα with ⟨b₀, hb₀⟩
    obtain ⟨μ, hμ⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G ⧸ N)
    let rG : G → G := fun g ↦ (normalRetract N g : G)
    let zHom : (Fin (m + 2) → G) → ℝ := inhomToHomFun (z.1 : (Fin (m + 1) → G) → ℝ)
    let b₀Hom : (Fin (m + 1) → N) → ℝ := inhomToHomFun (b₀ : (Fin m → N) → ℝ)
    let B : (Fin (m + 1) → G) → ℝ := fun v ↦ b₀Hom (normalRetract N ∘ v) - homPrism rG m zHom v
    have hBN : ∀ (x : N) (v : Fin (m + 1) → G), B (fun i ↦ (x : G) * v i) = B v := fun x v ↦ by
      dsimp only [B, b₀Hom]
      have h1 : normalRetract N ∘ (fun i ↦ (x : G) * v i) = fun i ↦ x * normalRetract N (v i) :=
        funext fun i ↦ normalRetract_mul_left N x (v i)
      have h2 : homPrism rG m zHom (fun i ↦ (x : G) * v i) = homPrism rG m zHom v :=
        Finset.sum_congr rfl fun j _ ↦ congrArg _ <| by
          rw [show mapPrismTuple rG m j (fun i ↦ (x : G) * v i) =
            fun i ↦ (x : G) * mapPrismTuple rG m j v i from funext fun i ↦ by
              dsimp only [mapPrismTuple, rG]; split_ifs
              · rfl
              · rw [normalRetract_mul_left, Subgroup.coe_mul]]
          exact inhomToHomFun_left_inv _ (x : G) _
      rw [h1, inhomToHomFun_left_inv, h2]; rfl
    have hB_bound : ∀ v, |B v| ≤ ‖b₀‖ + (m + 1 : ℝ) * ‖z.1‖ := fun v ↦
      (abs_sub _ _).trans (add_le_add
        (by rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero b₀ _)
        (abs_homPrism_le rG m (fun _ ↦ by
          rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z.1 _) v))
    have hdz : homD zHom = 0 := by
      rw [homD_inhomToHomFun, mem_boundedCocycles_iff.mp z.2]; funext v; simp [inhomToHomFun]
    have hdB : homD B = zHom := funext fun v ↦ by
      rw [homD_sub, show homD (fun u ↦ b₀Hom (normalRetract N ∘ u)) v =
          homD b₀Hom (normalRetract N ∘ v) from Finset.sum_congr rfl fun _ _ ↦ rfl]
      have hdb₀ : homD b₀Hom (normalRetract N ∘ v) = zHom (rG ∘ v) := by
        rw [homD_inhomToHomFun, hb₀]
        exact inhomToHomFun_comp_monoidHom N.subtype z.1 (normalRetract N ∘ v)
      have hprism := homPrism_succ_homD_add_homD_homPrism rG m zHom v
      rw [hdz, show homPrism rG (m + 1) (0 : (Fin (m + 3) → G) → ℝ) v = 0 by
        simp [homPrism], zero_add] at hprism
      rw [hdb₀, hprism]; ring
    let C := ‖b₀‖ + (m + 1 : ℝ) * ‖z.1‖
    have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
    let avgB := homAverage N μ B C hB_bound
    let b : ℓ^∞(Fin m → G, ℝ) := BoundedCochain.ofBound (homToInhomFun avgB) C hC (fun _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mean_quotFunToUCB_le N μ _ C hC (fun _ ↦ hB_bound _))
    refine ⟨b, ?_⟩; ext x
    rw [← homToInhomFun_homD_eq_boundedD (homAverage_left_inv N hμ hBN hB_bound) b rfl x]
    dsimp only [homToInhomFun, avgB]
    rw [homD_homAverage N μ hB_bound (D := ‖z.1‖) (fun v ↦ by
        rw [hdB, ← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z.1 _)
        (partialProdTuple x),
      homAverage_of_left_inv N μ (fun g v ↦ by rw [hdB]; exact inhomToHomFun_left_inv z.1 g v), hdB]
    exact congrFun (homToInhomFun_inhomToHomFun (z.1 : (Fin (m + 1) → G) → ℝ)) x

/-- Restriction `H_b^n(G; ℝ) →ₗ[ℝ] H_b^n(N; ℝ)^G` is injective when `G ⧸ N` is discrete amenable. -/
theorem boundedCohomologyRestrictionToConjInvariants_injective_of_amenable_quotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] (n : ℕ) :
    Function.Injective (boundedCohomologyRestrictionToConjInvariants N n) := fun _ _ h ↦
  boundedCohomologyMap_subtype_injective_of_amenable_quotient N n (congrArg Subtype.val h)

/-- Key degree-`1` norm estimate for trivial real coefficients: for every bounded `1`-cochain
`β : ℓ^∞(Fin 1 → H, ℝ)`, `‖β‖ ≤ ‖d_b^1 β‖`. -/
theorem norm_le_norm_boundedD_one {H : Type*} [Monoid H] (β : ℓ^∞(Fin 1 → H, ℝ)) :
    ‖β‖ ≤ ‖boundedD (Representation.trivial ℝ H ℝ) 1 β‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun g ↦ ?_
  rw [show g = ![g 0] from funext fun i ↦ by fin_cases i; rfl, Real.norm_eq_abs]
  set x := g 0; set D := ‖boundedD (Representation.trivial ℝ H ℝ) 1 β‖
  have hstep : ∀ a b : H, |β ![a * b] - β ![a] - β ![b]| ≤ D := fun a b ↦ by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (boundedD (Representation.trivial ℝ H ℝ) 1 β) ![a, b]
    rw [boundedD_one_apply, Representation.isTrivial_apply, Real.norm_eq_abs] at h
    rwa [show β ![a * b] - β ![a] - β ![b] = -(β ![b] - β ![a * b] + β ![a]) by ring, abs_neg]
  have hpow : ∀ k : ℕ, 1 ≤ k → |β ![x ^ k] - (k : ℝ) * β ![x]| ≤ ((k - 1 : ℕ) : ℝ) * D := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp
      · have h1 := ih (Nat.succ_le_succ (Nat.zero_le m))
        have h2 := hstep (x ^ (m + 1)) x
        rw [pow_succ, show β ![x ^ (m + 1) * x] - ((m + 1 + 1 : ℕ) : ℝ) * β ![x] =
            (β ![x ^ (m + 1) * x] - β ![x ^ (m + 1)] - β ![x]) +
              (β ![x ^ (m + 1)] - ((m + 1 : ℕ) : ℝ) * β ![x]) by push_cast; ring]
        refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans_eq ?_); push_cast; ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (‖β‖ / ε)
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  have hbound : |β ![x ^ (k + 1)] - (k + 1 : ℝ) * β ![x]| ≤ (k : ℝ) * D := by
    simpa [Nat.cast_add, Nat.cast_one] using hpow (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hmul : (k + 1 : ℝ) * |β ![x]| = |(k + 1 : ℝ) * β ![x]| := by
    rw [abs_mul, abs_of_nonneg hk_pos.le]
  have h2 := abs_sub_le (β ![x ^ (k + 1)]) 0 (β ![x ^ (k + 1)] - (k + 1 : ℝ) * β ![x])
  rw [sub_sub_cancel, sub_zero, zero_sub, abs_neg] at h2
  have hnormx : |β ![x ^ (k + 1)]| ≤ ‖β‖ := by
    rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero β ![x ^ (k + 1)]
  have hD0 : 0 ≤ D := norm_nonneg _
  have h1 : ‖β‖ < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  exact le_of_mul_le_mul_left (by nlinarith) hk_pos

/-- **Gromov's amenable-quotient surjectivity in degree `2`**: when `G ⧸ N` is discrete amenable,
restriction `H_b^2(G; ℝ) →ₗ[ℝ] H_b^2(N; ℝ)^G` is surjective. -/
theorem boundedCohomologyRestrictionToConjInvariants_two_surjective_of_amenable_quotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] :
    Function.Surjective (boundedCohomologyRestrictionToConjInvariants N 2) := by
  intro ⟨α, hα⟩
  obtain ⟨z₀, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ N ℝ) 2 α
  obtain ⟨μ, hμ⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G ⧸ N)
  let r : G → N := normalRetract N
  let z₀Hom : (Fin 3 → N) → ℝ := inhomToHomFun (z₀.1 : (Fin 2 → N) → ℝ)
  let Z : (Fin 3 → G) → ℝ := fun v ↦ z₀Hom (r ∘ v)
  have hZ_bound : ∀ v, |Z v| ≤ ‖z₀.1‖ := fun _ ↦ by
    rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z₀.1 _
  have hZN : ∀ (x : N) (v : Fin 3 → G), Z (fun i ↦ (x : G) * v i) = Z v := fun x v ↦ by
    dsimp only [Z, z₀Hom]
    rw [show (r ∘ fun i ↦ (x : G) * v i) = fun i ↦ x * (r ∘ v) i from
      funext fun i ↦ normalRetract_mul_left N x (v i), inhomToHomFun_left_inv]
  have hdZ : ∀ v : Fin 4 → G, homD Z v = 0 := fun v ↦ by
    rw [show homD Z v = homD z₀Hom (r ∘ v) from Finset.sum_congr rfl fun _ _ ↦ rfl,
      homD_inhomToHomFun, mem_boundedCocycles_iff.mp z₀.2]; rfl
  have hdz₀ : ∀ v : Fin 4 → N, homD z₀Hom v = 0 := fun v ↦ by
    rw [homD_inhomToHomFun, mem_boundedCocycles_iff.mp z₀.2]; rfl
  have hβ_exists : ∀ q : G ⧸ N, ∃ β : ℓ^∞(Fin 1 → N, ℝ),
      boundedD (Representation.trivial ℝ N ℝ) 1 β =
        boundedCochainMap (normalConjHom N (normalizedSection N q))
          (ContinuousLinearMap.id ℝ ℝ) 2 z₀.1 - z₀.1 ∧ ‖β‖ ≤ 2 * ‖z₀.1‖ := fun q ↦ by
    have hinv := (mem_boundedCohomologyConjInvariants_iff N).mp hα (normalizedSection N q)
    rw [boundedCohomologyConjAct_def, boundedCohomologyPullback_boundedCohomologyπ_eq,
      boundedCohomologyπ_eq_iff, coe_boundedCocyclesPullback_apply,
      mem_boundedCoboundaries_succ_iff] at hinv
    rcases hinv with ⟨β, hβ⟩; refine ⟨β, hβ, (norm_le_norm_boundedD_one β).trans ?_⟩
    rw [hβ]; refine (norm_sub_le _ _).trans ?_
    have hmap := norm_boundedCochainMap_le (normalConjHom N (normalizedSection N q))
      (ContinuousLinearMap.id ℝ ℝ) 2 z₀.1
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg z₀.1]
  choose β hβ_d hβ_norm using hβ_exists
  let t : (G ⧸ N) → G → N := fun q g ↦ normalConjHom N (normalizedSection N q) (r g)
  let t' : (G ⧸ N) → G → N := fun q g ↦ r ((normalizedSection N q)⁻¹ * g)
  let prismQ : (G ⧸ N) → (Fin 2 → G) → ℝ := fun q v ↦
    z₀Hom ![t q (v 0), t' q (v 0), t' q (v 1)] - z₀Hom ![t q (v 0), t q (v 1), t' q (v 1)]
  let B : (G ⧸ N) → (Fin 2 → G) → ℝ := fun q v ↦
    inhomToHomFun (β q : (Fin 1 → N) → ℝ) (r ∘ v) + prismQ q v
  have hd_prismQ : ∀ (q : G ⧸ N) (v : Fin 3 → G),
      homD (prismQ q) v = z₀Hom (t' q ∘ v) - z₀Hom (t q ∘ v) := fun q v ↦ by
    have hz : ∀ a b c d : N,
        z₀Hom ![b, c, d] - z₀Hom ![a, c, d] + z₀Hom ![a, b, d] - z₀Hom ![a, b, c] = 0 := by
      intro a b c d; have h0 := hdz₀ ![a, b, c, d]; dsimp only [homD] at h0
      rw [Fin.sum_univ_four,
        show (![a, b, c, d] ∘ (0 : Fin 4).succAbove) = ![b, c, d] by ext i; fin_cases i <;> rfl,
        show (![a, b, c, d] ∘ (1 : Fin 4).succAbove) = ![a, c, d] by ext i; fin_cases i <;> rfl,
        show (![a, b, c, d] ∘ (2 : Fin 4).succAbove) = ![a, b, d] by ext i; fin_cases i <;> rfl,
        show (![a, b, c, d] ∘ (3 : Fin 4).succAbove) = ![a, b, c] by ext i; fin_cases i <;> rfl]
        at h0
      have hp3 : (-1 : ℝ) ^ (3 : Fin 4).val = -1 := by norm_num
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, Fin.val_two,
        even_two, Even.neg_pow, one_pow, hp3] at h0; linarith
    have h1 := hz (t q (v 0)) (t q (v 1)) (t q (v 2)) (t' q (v 2))
    have h2 := hz (t q (v 0)) (t q (v 1)) (t' q (v 1)) (t' q (v 2))
    have h3 := hz (t q (v 0)) (t' q (v 0)) (t' q (v 1)) (t' q (v 2))
    dsimp only [homD, prismQ]
    rw [Fin.sum_univ_three,
      show (t q ∘ v) = ![t q (v 0), t q (v 1), t q (v 2)] by ext i; fin_cases i <;> rfl,
      show (t' q ∘ v) = ![t' q (v 0), t' q (v 1), t' q (v 2)] by ext i; fin_cases i <;> rfl]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, Fin.val_two,
      even_two, Even.neg_pow, one_pow, Function.comp_apply]
    change (z₀Hom ![t q (v 1), t' q (v 1), t' q (v 2)] -
        z₀Hom ![t q (v 1), t q (v 2), t' q (v 2)]) +
        -(z₀Hom ![t q (v 0), t' q (v 0), t' q (v 2)] - z₀Hom ![t q (v 0), t q (v 2), t' q (v 2)]) +
        (z₀Hom ![t q (v 0), t' q (v 0), t' q (v 1)] - z₀Hom ![t q (v 0), t q (v 1), t' q (v 1)]) =
      z₀Hom ![t' q (v 0), t' q (v 1), t' q (v 2)] - z₀Hom ![t q (v 0), t q (v 1), t q (v 2)]
    linarith
  have hdB : ∀ (q : G ⧸ N) (v : Fin 3 → G),
      homD (B q) v = Z (fun i ↦ (normalizedSection N q)⁻¹ * v i) - Z v := fun q v ↦ by
    rw [homD_add, show homD (fun u ↦ inhomToHomFun (β q : (Fin 1 → N) → ℝ) (r ∘ u)) v =
        homD (inhomToHomFun (β q : (Fin 1 → N) → ℝ)) (r ∘ v) from
          Finset.sum_congr rfl fun _ _ ↦ rfl,
      homD_inhomToHomFun, hβ_d q, hd_prismQ q v]
    have hsub_hom : inhomToHomFun ((boundedCochainMap (normalConjHom N (normalizedSection N q))
          (ContinuousLinearMap.id ℝ ℝ) 2 z₀.1 - z₀.1 : ℓ^∞(Fin 2 → N, ℝ)) : (Fin 2 → N) → ℝ)
        (r ∘ v) = z₀Hom (t q ∘ v) - z₀Hom (r ∘ v) := by
      dsimp only [inhomToHomFun, z₀Hom, t]
      rw [lp.coeFn_sub, Pi.sub_apply, boundedCochainMap_apply, ContinuousLinearMap.id_apply]
      congr 1; exact congrArg z₀.1 (funext fun i ↦ by simp [Function.comp_apply, map_mul, map_inv])
    rw [hsub_hom]; change z₀Hom (t q ∘ v) - Z v + (Z (fun i ↦ (normalizedSection N q)⁻¹ * v i) -
      z₀Hom (t q ∘ v)) = _; ring
  have hB_bound : ∀ (q : G ⧸ N) (v : Fin 2 → G), |B q v| ≤ 4 * ‖z₀.1‖ := fun q v ↦ by
    have h1 : |inhomToHomFun (β q : (Fin 1 → N) → ℝ) (r ∘ v)| ≤ 2 * ‖z₀.1‖ :=
      (show |inhomToHomFun (β q : (Fin 1 → N) → ℝ) (r ∘ v)| ≤ ‖β q‖ by
        rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero (β q) _).trans
        (hβ_norm q)
    have ha : |z₀Hom ![t q (v 0), t' q (v 0), t' q (v 1)]| ≤ ‖z₀.1‖ := by
      rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z₀.1 _
    have hb : |z₀Hom ![t q (v 0), t q (v 1), t' q (v 1)]| ≤ ‖z₀.1‖ := by
      rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z₀.1 _
    have hp : |prismQ q v| ≤ 2 * ‖z₀.1‖ :=
      (abs_sub _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  let avgZ : (Fin 3 → G) → ℝ := homAverage N μ Z ‖z₀.1‖ hZ_bound
  have hd_avgZ : ∀ v : Fin 4 → G, homD avgZ v = 0 := fun v ↦ by
    rw [homD_homAverage N μ hZ_bound (D := 0) (fun w ↦ by rw [hdZ]; simp) v]
    dsimp only [homAverage]
    rw [show quotFunToUCB N (fun q ↦ homD Z (fun i ↦ (normalizedSection N q)⁻¹ * v i)) 0
      (fun _ ↦ by rw [hdZ]; simp) = 0 from
      TauCeti.UCB.ext fun q ↦ by rw [quotFunToUCB_apply, hdZ]; rfl, map_zero]
  let zG_cochain : ℓ^∞(Fin 2 → G, ℝ) := BoundedCochain.ofBound (homToInhomFun avgZ) ‖z₀.1‖
    (norm_nonneg _) (fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_mean_quotFunToUCB_le N μ _ ‖z₀.1‖ (norm_nonneg _)
        (fun _ ↦ hZ_bound _))
  have hzG_cocycle : zG_cochain ∈ boundedCocycles (Representation.trivial ℝ G ℝ) 2 := by
    rw [mem_boundedCocycles_iff]; ext x
    rw [← homToInhomFun_homD_eq_boundedD (homAverage_left_inv N hμ hZN hZ_bound) zG_cochain rfl x]
    exact hd_avgZ (partialProdTuple x)
  refine ⟨boundedCohomologyπ (Representation.trivial ℝ G ℝ) 2 ⟨zG_cochain, hzG_cocycle⟩,
    Subtype.ext ?_⟩
  rw [coe_boundedCohomologyRestrictionToConjInvariants_apply, boundedCohomologyRestriction_def,
    boundedCohomologyPullback_boundedCohomologyπ_eq, boundedCohomologyπ_eq_iff,
    coe_boundedCocyclesPullback_apply, mem_boundedCoboundaries_succ_iff]
  let avgB : (Fin 2 → N) → ℝ := fun v ↦
    μ (quotFunToUCB N (fun q ↦ B q (N.subtype ∘ v)) (4 * ‖z₀.1‖) (fun q ↦ hB_bound q _))
  have havgB_inv : ∀ (x : N) (v : Fin 2 → N), avgB (fun i ↦ x * v i) = avgB v := fun x v ↦ by
    dsimp only [avgB]; congr 1; apply TauCeti.UCB.ext; intro q
    rw [quotFunToUCB_apply, quotFunToUCB_apply]; dsimp only [B, prismQ]
    have hr : ∀ y : N, r (N.subtype y) = y := fun y ↦ normalRetract_coe N y
    rw [show r ∘ (N.subtype ∘ (fun i ↦ x * v i)) = fun i ↦ x * (r ∘ (N.subtype ∘ v)) i from
      funext fun i ↦ by dsimp only [Function.comp_apply]; rw [hr (x * v i), hr (v i)],
      inhomToHomFun_left_inv]; congr 1
    have ht_mul : ∀ y : N, t q (N.subtype (x * y)) =
        normalConjHom N (normalizedSection N q) x * t q (N.subtype y) := fun y ↦ by
      dsimp only [t]; rw [hr (x * y), hr y, map_mul]
    have ht'_mul : ∀ y : N, t' q (N.subtype (x * y)) =
        normalConjHom N (normalizedSection N q) x * t' q (N.subtype y) := fun y ↦ by
      dsimp only [t']
      change normalRetract N ((normalizedSection N q)⁻¹ * ((x : G) * (y : G))) = _
      rw [show (normalizedSection N q)⁻¹ * ((x : G) * (y : G)) =
        (normalConjHom N (normalizedSection N q) x : G) * ((normalizedSection N q)⁻¹ * (y : G)) by
          simp [coe_normalConjHom_apply, mul_assoc], normalRetract_mul_left]; rfl
    have ha : z₀Hom ![t q (N.subtype (x * v 0)), t' q (N.subtype (x * v 0)),
        t' q (N.subtype (x * v 1))] =
        z₀Hom ![t q (N.subtype (v 0)), t' q (N.subtype (v 0)), t' q (N.subtype (v 1))] := by
      rw [show ![t q (N.subtype (x * v 0)), t' q (N.subtype (x * v 0)),
          t' q (N.subtype (x * v 1))] = fun i ↦ normalConjHom N (normalizedSection N q) x *
            ![t q (N.subtype (v 0)), t' q (N.subtype (v 0)), t' q (N.subtype (v 1))] i from
        funext fun i ↦ by fin_cases i; exacts [ht_mul _, ht'_mul _, ht'_mul _]]
      exact inhomToHomFun_left_inv _ _ _
    have hb : z₀Hom ![t q (N.subtype (x * v 0)), t q (N.subtype (x * v 1)),
        t' q (N.subtype (x * v 1))] =
        z₀Hom ![t q (N.subtype (v 0)), t q (N.subtype (v 1)), t' q (N.subtype (v 1))] := by
      rw [show ![t q (N.subtype (x * v 0)), t q (N.subtype (x * v 1)),
          t' q (N.subtype (x * v 1))] = fun i ↦ normalConjHom N (normalizedSection N q) x *
            ![t q (N.subtype (v 0)), t q (N.subtype (v 1)), t' q (N.subtype (v 1))] i from
        funext fun i ↦ by fin_cases i; exacts [ht_mul _, ht_mul _, ht'_mul _]]
      exact inhomToHomFun_left_inv _ _ _
    dsimp only [Function.comp_apply]; rw [ha, hb]
  let bN : ℓ^∞(Fin 1 → N, ℝ) := BoundedCochain.ofBound (homToInhomFun avgB) (4 * ‖z₀.1‖)
    (mul_nonneg (by norm_num) (norm_nonneg _)) (fun _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mean_quotFunToUCB_le N μ _ (4 * ‖z₀.1‖) (mul_nonneg (by norm_num) (norm_nonneg _))
        (fun q ↦ hB_bound q _))
  refine ⟨bN, ?_⟩; ext x; rw [← homToInhomFun_homD_eq_boundedD havgB_inv bN rfl x]
  have hd_avgB : ∀ v : Fin 3 → N, homD avgB v = avgZ (N.subtype ∘ v) - z₀Hom v := fun v ↦ by
    dsimp only [homD, avgB]
    rw [show (∑ i : Fin 3, (-1 : ℝ) ^ i.val *
          μ (quotFunToUCB N (fun q ↦ B q (N.subtype ∘ (v ∘ i.succAbove))) (4 * ‖z₀.1‖)
            (fun q ↦ hB_bound q _))) =
        μ (∑ i : Fin 3, (-1 : ℝ) ^ i.val •
          quotFunToUCB N (fun q ↦ B q (N.subtype ∘ (v ∘ i.succAbove))) (4 * ‖z₀.1‖)
            (fun q ↦ hB_bound q _)) by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]]
    rw [show (∑ i : Fin 3, (-1 : ℝ) ^ i.val •
          quotFunToUCB N (fun q ↦ B q (N.subtype ∘ (v ∘ i.succAbove))) (4 * ‖z₀.1‖)
            (fun q ↦ hB_bound q _)) =
        quotFunToUCB N (fun q ↦ Z (fun i ↦ (normalizedSection N q)⁻¹ * (N.subtype (v i))))
          ‖z₀.1‖ (fun _ ↦ hZ_bound _) - algebraMap ℝ (TauCeti.UCB (G ⧸ N)) (z₀Hom v) from
      TauCeti.UCB.ext fun q ↦ by
        rw [← TauCeti.Mean.eval_apply q, map_sum, ← TauCeti.Mean.eval_apply q, map_sub,
          TauCeti.Mean.map_algebraMap, TauCeti.Mean.eval_apply, quotFunToUCB_apply,
          show (∑ i : Fin 3, TauCeti.Mean.eval (G ⧸ N) q ((-1 : ℝ) ^ i.val •
              quotFunToUCB N (fun q ↦ B q (N.subtype ∘ (v ∘ i.succAbove))) (4 * ‖z₀.1‖)
                (fun q ↦ hB_bound q _))) = homD (B q) (N.subtype ∘ v) from
            Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, smul_eq_mul, TauCeti.Mean.eval_apply, quotFunToUCB_apply]; rfl,
          hdB q (N.subtype ∘ v), show Z (N.subtype ∘ v) = z₀Hom v from by
            dsimp only [Z]; congr 1; exact funext fun i ↦ normalRetract_coe N (v i)]; rfl,
      map_sub, μ.map_algebraMap]; rfl
  dsimp only [homToInhomFun]
  rw [hd_avgB (partialProdTuple x), lp.coeFn_sub, Pi.sub_apply, boundedCochainMap_apply,
    ContinuousLinearMap.id_apply]
  have h1 : avgZ (N.subtype ∘ partialProdTuple x) = zG_cochain (N.subtype ∘ x) := by
    rw [show N.subtype ∘ partialProdTuple x = partialProdTuple (N.subtype ∘ x) from
      funext fun i ↦ by fin_cases i <;> rfl]; rfl
  have h2 : z₀Hom (partialProdTuple x) = z₀.1 x :=
    congrFun (homToInhomFun_inhomToHomFun (z₀.1 : (Fin 2 → N) → ℝ)) x
  rw [h1, h2]

/-- **Gromov's amenable-quotient isomorphism in degree `2`**: for a normal subgroup `N ◁ G` with
discrete amenable quotient `G ⧸ N`, restriction induces `H_b^2(G; ℝ) ≃ₗ[ℝ] H_b^2(N; ℝ)^G`. -/
noncomputable def boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] :
    BoundedCohomology (Representation.trivial ℝ G ℝ) 2 ≃ₗ[ℝ] boundedCohomologyConjInvariants N 2 :=
  LinearEquiv.ofBijective (boundedCohomologyRestrictionToConjInvariants N 2)
    ⟨boundedCohomologyRestrictionToConjInvariants_injective_of_amenable_quotient N 2,
      boundedCohomologyRestrictionToConjInvariants_two_surjective_of_amenable_quotient N⟩

/-- Definitional unfolding of `boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient`. -/
theorem boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient_def
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] :
    (boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N :
      BoundedCohomology (Representation.trivial ℝ G ℝ) 2 →ₗ[ℝ]
        boundedCohomologyConjInvariants N 2) = boundedCohomologyRestrictionToConjInvariants N 2 :=
  rfl

/-- Evaluation of `boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient` agrees with
`boundedCohomologyRestrictionToConjInvariants N 2`. -/
@[simp, grind =] theorem boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient_apply
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (α : BoundedCohomology (Representation.trivial ℝ G ℝ) 2) :
    boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N α =
      boundedCohomologyRestrictionToConjInvariants N 2 α := rfl

/-- Bijectivity of `boundedCohomologyRestrictionToConjInvariants N 2` for amenable quotients. -/
theorem boundedCohomologyRestrictionToConjInvariants_two_bijective_of_amenable_quotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] :
    Function.Bijective (boundedCohomologyRestrictionToConjInvariants N 2) :=
  (boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N).bijective

end AmenableQuotient

section NonVacuity

/-- Concrete non-vacuity witness: for any nontrivial alphabet `α`, the conjugation-invariant
degree-`2` bounded cohomology `H_b^2(⊤; ℝ)^(FreeGroup α)` is nontrivial, witnessed via
`boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient` on the finite (hence amenable)
quotient `FreeGroup α ⧸ ⊤`. -/
theorem nontrivial_boundedCohomologyConjInvariants_two_freeGroup {α : Type} [Nontrivial α] :
    Nontrivial (boundedCohomologyConjInvariants (⊤ : Subgroup (FreeGroup α)) 2) := by
  let _ : TopologicalSpace (FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α))) := ⊥
  have _ : DiscreteTopology (FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α))) := ⟨rfl⟩
  exact (boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient
    (⊤ : Subgroup (FreeGroup α))).symm.toEquiv.nontrivial

end NonVacuity

end groupCohomology
