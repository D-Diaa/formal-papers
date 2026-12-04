module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

import Mathlib.Data.Fintype.Perm

/-!
# Exterior-Power Chern Roots, the Borel–Serre Identity, and Twisted Alternating Sums

Formal exterior-power Chern roots $\Lambda^p(x)$ over arbitrary finite index sets and commutative
rings, the integral and rational Borel–Serre identities, the index-weighted exterior Chern
character formulas, the line-bundle twisted exterior sum reindexing and degree-$n$ evaluation, and
`[Nontrivial R]` non-vacuity and sign-separation witnesses.

## Main declarations

- `AlgebraicTopology.exteriorChernRoots`, `AlgebraicTopology.exteriorPowersetEquiv`,
  `AlgebraicTopology.exteriorChernRoots_comp_equiv`, `AlgebraicTopology.map_exteriorChernRoots`,
  `AlgebraicTopology.exteriorChernRoots_neg`,
  `AlgebraicTopology.firstChernClass_exteriorChernRoots`,
  `AlgebraicTopology.chernClass_one_exteriorChernRoots`:
  formal Chern roots of $\Lambda^p E$, functoriality, negation, and first Chern class.
- `AlgebraicTopology.sum_neg_one_pow_chernCharPow_exteriorChernRoots`,
  `AlgebraicTopology.sum_neg_one_pow_chernCharPow_exteriorChernRoots_of_lt`,
  `AlgebraicTopology.sum_neg_one_pow_chernCharPow_exteriorChernRoots_top`,
  `AlgebraicTopology.sum_neg_one_pow_chernChar_exteriorChernRoots`,
  `AlgebraicTopology.sum_neg_one_pow_chernChar_exteriorChernRoots_of_lt`,
  `AlgebraicTopology.sum_neg_one_pow_chernChar_exteriorChernRoots_top`:
  integral and rational Borel–Serre alternating exterior Chern character identities.
- `AlgebraicTopology.sum_index_neg_one_pow_chernCharPow_exterior_of_add_two_le`,
  `AlgebraicTopology.sum_index_neg_one_pow_chernCharPow_exterior_of_add_one_eq`,
  `AlgebraicTopology.two_mul_sum_index_neg_one_pow_chernCharPow_exterior`,
  `AlgebraicTopology.sum_index_neg_one_pow_chernChar_exterior_of_add_two_le`,
  `AlgebraicTopology.sum_index_neg_one_pow_chernChar_exterior_of_add_one_eq`,
  `AlgebraicTopology.sum_index_neg_one_pow_chernChar_exterior`:
  index-weighted alternating exterior Chern character identities ($p \le n - 2$, $p = n - 1$,
  $p = n$).
- `AlgebraicTopology.sum_neg_one_pow_succ_mul_twisted_step`,
  `AlgebraicTopology.chernClass_sumElim_unit`, `AlgebraicTopology.chernChar_tensorRoots_unit`,
  `AlgebraicTopology.sum_twisted_exterior_chernCharPow`,
  `AlgebraicTopology.sum_twisted_exterior_chernChar`,
  `AlgebraicTopology.sum_twisted_exterior_chernChar_of_lt`,
  `AlgebraicTopology.sum_twisted_exterior_chernChar_top`,
  `AlgebraicTopology.sum_twisted_exterior_chernChar_top_of_pos`:
  line-bundle twisted exterior sum reindexing and degree-$\le n$ evaluations.
- `AlgebraicTopology.exists_borelSerre_ne_zero`,
  `AlgebraicTopology.exists_twisted_exterior_ne_zero`,
  `AlgebraicTopology.twisted_step_sign_separation_int`,
  `AlgebraicTopology.index_weighted_exterior_sign_separation_rat`:
  `[Nontrivial R]` witnesses and concrete sign-separation evaluations.
-/

public section

namespace AlgebraicTopology

section ExteriorChernRoots

section AddCommMonoid

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R] [AddCommMonoid S]

/-- Formal Chern roots of $\Lambda^p(x)$: sums $\sum_{i \in s} x_i$ over $p$-subsets $s$. -/
@[expose] def exteriorChernRoots (x : ι → R) (p : ℕ) :
    ↥((Finset.univ : Finset ι).powersetCard p) → R := fun s ↦ ∑ i ∈ s.1, x i

/-- Definitional expansion of `exteriorChernRoots`. -/
lemma exteriorChernRoots_def (x : ι → R) (p : ℕ) :
    exteriorChernRoots x p = fun s ↦ ∑ i ∈ s.1, x i := rfl

/-- Evaluation of `exteriorChernRoots x p` at a $p$-element subset $s$. -/
@[simp, grind =] lemma exteriorChernRoots_apply (x : ι → R) (p : ℕ)
    (s : ↥((Finset.univ : Finset ι).powersetCard p)) :
    exteriorChernRoots x p s = ∑ i ∈ s.1, x i := rfl

/-- Equivalence on $p$-element subsets induced by a bijection $e : \iota \simeq \kappa$. -/
@[expose] def exteriorPowersetEquiv (e : ι ≃ κ) (p : ℕ) :
    ↥((Finset.univ : Finset ι).powersetCard p) ≃
      ↥((Finset.univ : Finset κ).powersetCard p) where
  toFun s := ⟨s.1.map e.toEmbedding, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp s.2).2⟩⟩
  invFun t := ⟨t.1.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp t.2).2⟩⟩
  left_inv s := Subtype.ext (by ext a; simp)
  right_inv t := Subtype.ext (by ext b; simp)

/-- Underlying finset image of `exteriorPowersetEquiv e p s`. -/
@[simp, grind =] lemma exteriorPowersetEquiv_coe (e : ι ≃ κ) (p : ℕ)
    (s : ↥((Finset.univ : Finset ι).powersetCard p)) :
    (exteriorPowersetEquiv e p s).1 = s.1.map e.toEmbedding := rfl

/-- Inverse equivalence of `exteriorPowersetEquiv e p`. -/
@[simp, grind =] lemma exteriorPowersetEquiv_symm (e : ι ≃ κ) (p : ℕ) :
    (exteriorPowersetEquiv e p).symm = exteriorPowersetEquiv e.symm p := rfl

/-- Functoriality of `exteriorPowersetEquiv` on the identity bijection. -/
@[simp] lemma exteriorPowersetEquiv_refl (p : ℕ) :
    exteriorPowersetEquiv (Equiv.refl ι) p = Equiv.refl _ := by ext s a; simp

/-- Functoriality of `exteriorPowersetEquiv` under composition of bijections. -/
@[simp] lemma exteriorPowersetEquiv_trans {μ : Type*} [Fintype μ] (e₁ : ι ≃ κ) (e₂ : κ ≃ μ)
    (p : ℕ) :
    (exteriorPowersetEquiv e₁ p).trans (exteriorPowersetEquiv e₂ p) =
      exteriorPowersetEquiv (e₁.trans e₂) p := by
  ext s a
  simp only [Equiv.trans_apply, exteriorPowersetEquiv_coe, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩,
    by rintro ⟨c, hc, rfl⟩; exact ⟨e₁ c, ⟨c, hc, rfl⟩, rfl⟩⟩

/-- Reindexing invariance of `exteriorChernRoots` under a bijection $e : \iota \simeq \kappa$. -/
theorem exteriorChernRoots_comp_equiv (e : ι ≃ κ) (x : κ → R) (p : ℕ) :
    exteriorChernRoots (x ∘ e) p = exteriorChernRoots x p ∘ exteriorPowersetEquiv e p := by
  ext s; simp [exteriorChernRoots_apply, Finset.sum_map]

/-- Additive homomorphism functoriality of `exteriorChernRoots`. -/
theorem map_exteriorChernRoots {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)
    (x : ι → R) (p : ℕ) : f ∘ exteriorChernRoots x p = exteriorChernRoots (f ∘ x) p := by
  ext s; simp [exteriorChernRoots_apply, map_sum]

/-- Exterior Chern roots of the zero root family vanish identically. -/
@[simp, grind =] theorem exteriorChernRoots_zero (p : ℕ) :
    exteriorChernRoots (0 : ι → R) p = 0 := by ext s; simp [exteriorChernRoots_apply]

/-- Degree-$0$ exterior Chern roots vanish identically. -/
@[simp, grind =] theorem exteriorChernRoots_zero_deg (x : ι → R) :
    exteriorChernRoots x 0 = 0 := by
  ext s; simp [exteriorChernRoots_apply,
    Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp s.2).2]

end AddCommMonoid

section AddCommGroup

variable {ι R : Type*} [Fintype ι] [AddCommGroup R]

/-- Negation compatibility for exterior Chern roots: $\Lambda^p(-x) = -\Lambda^p(x)$. -/
@[simp, grind =] theorem exteriorChernRoots_neg (x : ι → R) (p : ℕ) :
    exteriorChernRoots (-x) p = -exteriorChernRoots x p := by
  ext s; simp [exteriorChernRoots_apply, Finset.sum_neg_distrib]

end AddCommGroup

section CommSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Trace of degree-$0$ exterior Chern roots vanishes: $c_1^{\mathrm{tr}}(\Lambda^0 x) = 0$. -/
theorem firstChernClass_exteriorChernRoots_zero (x : ι → R) :
    firstChernClass (exteriorChernRoots x 0) = 0 := by simp [firstChernClass_def]

/-- Trace of $(p+1)$-st exterior Chern roots:
$c_1^{\mathrm{tr}}(\Lambda^{p+1} x) = \binom{|\iota| - 1}{p} \cdot c_1^{\mathrm{tr}}(x)$. -/
theorem firstChernClass_exteriorChernRoots_succ (x : ι → R) (p : ℕ) :
    firstChernClass (exteriorChernRoots x (p + 1)) =
      (Fintype.card ι - 1).choose p • firstChernClass x := by
  classical
  rw [firstChernClass_def, firstChernClass_def]
  simp_rw [exteriorChernRoots_apply]
  rw [Finset.sum_coe_sort (Finset.univ.powersetCard (p + 1)) (fun s ↦ ∑ i ∈ s, x i)]
  calc ∑ s ∈ Finset.univ.powersetCard (p + 1), ∑ i ∈ s, x i
    _ = ∑ s ∈ Finset.univ.powersetCard (p + 1), ∑ i : ι, if i ∈ s then x i else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; simp
    _ = ∑ i : ι, ∑ s ∈ Finset.univ.powersetCard (p + 1), if {i} ⊆ s then x i else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [Finset.singleton_subset_iff]
    _ = ∑ i : ι, (Fintype.card ι - 1).choose p • x i := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          Finset.card_filter_powersetCard_subset {i} Finset.univ (p + 1)
            (Finset.subset_univ _) (by simp), Finset.card_univ, Finset.card_singleton,
          Nat.add_sub_cancel]
    _ = (Fintype.card ι - 1).choose p • ∑ i : ι, x i := (Finset.smul_sum).symm

/-- Trace of $p$-th exterior Chern roots for all $p \in \mathbb{N}$. -/
theorem firstChernClass_exteriorChernRoots (x : ι → R) (p : ℕ) :
    firstChernClass (exteriorChernRoots x p) =
      if p = 0 then 0 else (Fintype.card ι - 1).choose (p - 1) • firstChernClass x := by
  cases p with | zero => simp | succ q => simp [firstChernClass_exteriorChernRoots_succ]

/-- First Chern class of $\Lambda^0(x)$ vanishes: $c_1(\Lambda^0 x) = 0$. -/
theorem chernClass_one_exteriorChernRoots_zero (x : ι → R) :
    chernClass (exteriorChernRoots x 0) 1 = 0 := by
  rw [chernClass_one, firstChernClass_exteriorChernRoots_zero]

/-- First Chern class of $\Lambda^{p+1}(x)$:
$c_1(\Lambda^{p+1} x) = \binom{|\iota| - 1}{p} c_1(x)$. -/
theorem chernClass_one_exteriorChernRoots_succ (x : ι → R) (p : ℕ) :
    chernClass (exteriorChernRoots x (p + 1)) 1 =
      ((Fintype.card ι - 1).choose p : R) * chernClass x 1 := by
  rw [chernClass_one, firstChernClass_exteriorChernRoots_succ, nsmul_eq_mul, chernClass_one]

/-- First Chern class of $\Lambda^p(x)$ for all $p \in \mathbb{N}$. -/
theorem chernClass_one_exteriorChernRoots (x : ι → R) (p : ℕ) :
    chernClass (exteriorChernRoots x p) 1 =
      if p = 0 then 0 else ((Fintype.card ι - 1).choose (p - 1) : R) * chernClass x 1 := by
  cases p with
  | zero => simp
  | succ q =>
      rw [ite_eq_right (Nat.succ_ne_zero q), Nat.add_sub_cancel,
        chernClass_one_exteriorChernRoots_succ]

/-- Positive-degree power-sum Chern character of $\Lambda^0(x)$ vanishes. -/
theorem chernCharPow_exteriorChernRoots_zero_deg (x : ι → R) (k : ℕ) :
    chernCharPow (exteriorChernRoots x 0) (k + 1) = 0 := by simp [chernCharPow_def]

/-- Positive-degree rational Chern character of $\Lambda^0(x)$ vanishes. -/
theorem chernChar_exteriorChernRoots_zero_deg [Algebra ℚ R] (x : ι → R) (k : ℕ) :
    chernChar (exteriorChernRoots x 0) (k + 1) = 0 := by
  rw [chernChar_def, chernCharPow_exteriorChernRoots_zero_deg, smul_zero]

end CommSemiring

end ExteriorChernRoots

section CombinatorialHelpers

private lemma sum_weight_mul_chernCharPow_exterior {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {n : ℕ} (hn : Fintype.card ι = n) (w : ℕ → R) (x : ι → R) (p : ℕ) :
    ∑ i ∈ Finset.range (n + 1), w i * chernCharPow (exteriorChernRoots x i) p =
      ∑ f : Fin p → ι, (∏ j : Fin p, x (f j)) *
        ∑ j ∈ Finset.range (n - (Finset.univ.image f).card + 1),
          w ((Finset.univ.image f).card + j) *
            ((n - (Finset.univ.image f).card).choose j : R) := by
  have hpow (i : ℕ) : chernCharPow (exteriorChernRoots x i) p =
      ∑ f : Fin p → ι,
        (((Finset.univ.powersetCard i).filter (Finset.univ.image f ⊆ ·)).card : R) *
          ∏ j : Fin p, x (f j) := by
    rw [chernCharPow_def]; simp_rw [exteriorChernRoots_apply]
    rw [Finset.sum_coe_sort (Finset.univ.powersetCard i) (fun s ↦ (∑ a ∈ s, x a) ^ p)]
    calc ∑ s ∈ Finset.univ.powersetCard i, (∑ a ∈ s, x a) ^ p
      _ = ∑ s ∈ Finset.univ.powersetCard i,
            ∑ f : Fin p → ι, if Finset.univ.image f ⊆ s then ∏ j : Fin p, x (f j) else 0 :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_pow', ← Finset.sum_filter]
            exact Finset.sum_congr (by ext f; simp [Finset.subset_iff]) fun _ _ ↦ rfl
      _ = ∑ f : Fin p → ι, ∑ s ∈ Finset.univ.powersetCard i,
            if Finset.univ.image f ⊆ s then ∏ j : Fin p, x (f j) else 0 := Finset.sum_comm
      _ = ∑ f : Fin p → ι,
            (((Finset.univ.powersetCard i).filter (Finset.univ.image f ⊆ ·)).card : R) *
              ∏ j : Fin p, x (f j) := Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite]
  simp_rw [hpow, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  set k : ℕ := (Finset.univ.image f).card
  have hkn : k ≤ n := hn ▸ Finset.card_le_univ _
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ n + 1)]
  have hzero : ∑ i ∈ Finset.range k,
      w i * ((((Finset.univ.powersetCard i).filter (Finset.univ.image f ⊆ ·)).card : R) *
        ∏ j : Fin p, x (f j)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hik : i < k := Finset.mem_range.mp hi
    have hempty : (Finset.univ.powersetCard i).filter (Finset.univ.image f ⊆ ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun s hs hsub ↦ by
        have hle := Finset.card_le_card hsub; rw [(Finset.mem_powersetCard.mp hs).2] at hle; omega
    simp [hempty]
  rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_filter_powersetCard_subset (Finset.univ.image f) Finset.univ (k + j)
    (Finset.subset_univ _) (by omega), Finset.card_univ, hn, Nat.add_sub_cancel_left]; ring

private lemma ring_alternating_sum_range_choose {R : Type*} [CommRing R] (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R)) =
      if m = 0 then 1 else 0 := by
  have hz := congrArg (Int.castRingHom R) (Int.alternating_sum_range_choose (n := m))
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at hz
  rw [hz]; split_ifs <;> simp

private lemma ring_sum_neg_one_pow_add_mul_choose {R : Type*} [CommRing R] (k m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * ((k + j : ℕ) : R) * (m.choose j : R)) =
      if m = 0 then (k : R) else if m = 1 then -1 else 0 := by
  rcases m with _ | _ | r
  · simp
  · simp [Finset.sum_range_succ]
  · have h1 : (∑ j ∈ Finset.range (r + 3),
        (-1 : R) ^ j * (k : R) * ((r + 2).choose j : R)) = 0 := by
      rw [show (∑ j ∈ Finset.range (r + 3), (-1 : R) ^ j * (k : R) * ((r + 2).choose j : R)) =
          (k : R) * ∑ j ∈ Finset.range (r + 3), (-1 : R) ^ j * ((r + 2).choose j : R) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ring_alternating_sum_range_choose]; simp
    have h2 : (∑ j ∈ Finset.range (r + 3),
        (-1 : R) ^ j * (j : R) * ((r + 2).choose j : R)) = 0 := by
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hterm (j : ℕ) : (-1 : R) ^ (j + 1) * ((j + 1 : ℕ) : R) * ((r + 2).choose (j + 1) : R) =
          -((r + 2 : ℕ) : R) * ((-1 : R) ^ j * ((r + 1).choose j : R)) := by
        have hch : ((j + 1 : ℕ) : R) * ((r + 2).choose (j + 1) : R) =
            ((r + 2 : ℕ) : R) * ((r + 1).choose j : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm (j + 1),
            (Nat.add_one_mul_choose_eq (r + 1) j).symm]
        rw [pow_succ, show (-1 : R) ^ j * -1 * ↑(j + 1) * ↑((r + 2).choose (j + 1)) =
          -((-1 : R) ^ j * (↑(j + 1) * ↑((r + 2).choose (j + 1)))) by ring, hch]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
        ring_alternating_sum_range_choose]; simp
    have hsplit : (∑ j ∈ Finset.range (r + 3),
          (-1 : R) ^ j * ((k + j : ℕ) : R) * ((r + 2).choose j : R)) =
        (∑ j ∈ Finset.range (r + 3), (-1 : R) ^ j * (k : R) * ((r + 2).choose j : R)) +
          ∑ j ∈ Finset.range (r + 3), (-1 : R) ^ j * (j : R) * ((r + 2).choose j : R) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hsplit, h1, h2, zero_add]; simp

private lemma sum_card_image_eq_card_domain {α ι R : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [CommRing R] {m : ℕ} (hα : Fintype.card α = m)
    (φ : Finset ι → R) :
    ∑ g ∈ Finset.univ.filter (fun g : α → ι ↦ (Finset.univ.image g).card = m),
        φ (Finset.univ.image g) =
      (m.factorial : R) * ∑ t ∈ (Finset.univ : Finset ι).powersetCard m, φ t := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun g : α → ι ↦ Finset.univ.image g) (t := (Finset.univ : Finset ι).powersetCard m)
    (fun g hg ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htcard : t.card = m := (Finset.mem_powersetCard.mp ht).2
  have hfiber : ((Finset.univ.filter fun g : α → ι ↦ (Finset.univ.image g).card = m).filter
      fun g ↦ Finset.univ.image g = t).card = m.factorial := by
    have heq : Fintype.card {g : α → ι // Finset.univ.image g = t} = Fintype.card (α ≃ ↥t) := by
      refine Fintype.card_congr ⟨fun g ↦ Equiv.ofBijective
          (fun a ↦ ⟨g.1 a, (Finset.ext_iff.mp g.2 (g.1 a)).mp
            (Finset.mem_image_of_mem g.1 (Finset.mem_univ a))⟩)
          ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun ⟨b, hb⟩ ↦ by
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ((Finset.ext_iff.mp g.2 b).mpr hb)
            exact ⟨a, Subtype.ext ha⟩, by rw [hα, Fintype.card_coe, htcard]⟩),
        fun e ↦ ⟨fun a ↦ (e a).1, by
          ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; exact (e a).2,
            fun hb ↦ ⟨e.symm ⟨b, hb⟩, by simp⟩⟩⟩,
        fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl⟩
    rw [Fintype.card_subtype] at heq
    have hfilt : (Finset.univ.filter fun g : α → ι ↦ (Finset.univ.image g).card = m).filter
        (fun g ↦ Finset.univ.image g = t) =
        Finset.univ.filter (fun g : α → ι ↦ Finset.univ.image g = t) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h, htcard]
    rw [hfilt, heq,
      Fintype.card_equiv (Fintype.equivOfCardEq (by rw [hα, Fintype.card_coe, htcard])), hα]
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
    hfiber, nsmul_eq_mul]

private lemma sum_prod_card_image_eq {α ι R : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] [CommRing R] {m : ℕ} (hα : Fintype.card α = m) (x : ι → R) :
    ∑ g ∈ Finset.univ.filter (fun g : α → ι ↦ (Finset.univ.image g).card = m),
        ∏ j : α, x (g j) =
      (m.factorial : R) * chernClass x m := by
  rw [chernClass_eq_sum_powersetCard, ← sum_card_image_eq_card_domain hα (fun t ↦ ∏ c ∈ t, x c)]
  exact Finset.sum_congr rfl fun g hg ↦ (Finset.prod_image <| Finset.card_image_iff.mp <| by
    rw [(Finset.mem_filter.mp hg).2, Finset.card_univ, hα]).symm

private lemma sum_powersetCard_pred {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {m : ℕ} (hm : Fintype.card ι = m + 1) (φ : Finset ι → R) :
    ∑ t ∈ (Finset.univ : Finset ι).powersetCard m, φ t = ∑ a : ι, φ (Finset.univ.erase a) := by
  refine (Finset.sum_bij (fun a _ ↦ Finset.univ.erase a) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro a _; rw [Finset.mem_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hm]; exact ⟨Finset.subset_univ _, by omega⟩
  · intro a₁ _ a₂ _ h; by_contra hne
    have ha : a₁ ∈ Finset.univ.erase a₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a₁⟩
    rw [← h] at ha; exact (Finset.mem_erase.mp ha).1 rfl
  · intro t ht; rw [Finset.mem_powersetCard] at ht
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset ht.1, Finset.card_univ, hm, ht.2]; omega)
    refine ⟨a, Finset.mem_univ a, ?_⟩
    ext c; have hc := Finset.ext_iff.mp ha c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_erase] at hc ⊢; tauto

private lemma card_collision_pairs_eq_two {ι : Type*} [DecidableEq ι] {r : ℕ}
    {f : Fin (r + 2) → ι} (hf : (Finset.univ.image f).card = r + 1) :
    (Finset.univ.filter fun p : Fin (r + 2) × Fin (r + 2) ↦
      p.1 ≠ p.2 ∧ f p.1 = f p.2).card = 2 := by
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have hcard := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_univ, Fintype.card_fin] at hcard; omega
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨u₀, v₀, hfeq, huv⟩ := hnotinj
  have him : (Finset.univ.erase v₀).image f = Finset.univ.image f := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    refine ⟨fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    by_cases hwv : w = v₀
    · rw [hwv] at hw; exact ⟨u₀, huv, hfeq.trans hw⟩
    · exact ⟨w, hwv, hw⟩
  have hinjOn : Set.InjOn f (Finset.univ.erase v₀) := by
    rw [← Finset.card_image_iff, him, hf, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin]; omega
  have hfilt : (Finset.univ.filter fun p : Fin (r + 2) × Fin (r + 2) ↦
        p.1 ≠ p.2 ∧ f p.1 = f p.2) = {(u₀, v₀), (v₀, u₀)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨huv', hfeq'⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      [exact ⟨huv, hfeq⟩; exact ⟨Ne.symm huv, hfeq.symm⟩]⟩
    by_cases hv : v = v₀
    · subst hv
      exact Or.inl ⟨hinjOn (Finset.mem_erase.mpr ⟨huv', Finset.mem_univ u⟩)
        (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u₀⟩) (hfeq'.trans hfeq.symm), rfl⟩
    · have hu : u = v₀ := by
        by_contra hu'
        exact huv' (hinjOn (Finset.mem_erase.mpr ⟨hu', Finset.mem_univ u⟩)
          (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩) hfeq')
      subst hu
      exact Or.inr ⟨rfl, hinjOn (Finset.mem_erase.mpr ⟨Ne.symm huv', Finset.mem_univ v⟩)
        (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u₀⟩) (hfeq'.symm.trans hfeq.symm)⟩
  rw [hfilt, Finset.card_pair (by intro h; exact huv (congrArg Prod.fst h))]

private lemma two_mul_sum_prod_card_image_eq_pred {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {m : ℕ} (hm : Fintype.card ι = m + 1) (x : ι → R) :
    2 * ∑ f ∈ Finset.univ.filter (fun f : Fin (m + 1) → ι ↦ (Finset.univ.image f).card = m),
        ∏ j : Fin (m + 1), x (f j) =
      ((m + 1).factorial : R) * (chernClass x 1 * chernClass x m - ((m + 1 : ℕ) : R) *
        chernClass x (m + 1)) := by
  rcases m with _ | r
  · have hempty : Finset.univ.filter
        (fun f : Fin 1 → ι ↦ (Finset.univ.image f).card = 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun f _ ↦
        (Finset.card_pos.mpr ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩).ne'
    rw [hempty]; simp
  · set S := Finset.univ.filter (fun f : Fin (r + 2) → ι ↦ (Finset.univ.image f).card = r + 1)
    have h2 : 2 * ∑ f ∈ S, ∏ j : Fin (r + 2), x (f j) =
        ∑ v : Fin (r + 2), ∑ u : ↥(Finset.univ.erase v),
          ∑ f ∈ S.filter (fun f ↦ f u.1 = f v), ∏ j : Fin (r + 2), x (f j) := by
      calc 2 * ∑ f ∈ S, ∏ j : Fin (r + 2), x (f j)
        _ = ∑ f ∈ S, ∑ _p ∈ Finset.univ.filter
              (fun p : Fin (r + 2) × Fin (r + 2) ↦ p.1 ≠ p.2 ∧ f p.1 = f p.2),
              ∏ j : Fin (r + 2), x (f j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
            rw [Finset.sum_const, card_collision_pairs_eq_two (Finset.mem_filter.mp hf).2,
              nsmul_eq_mul, Nat.cast_ofNat]
        _ = ∑ f ∈ S, ∑ v : Fin (r + 2), ∑ u : ↥(Finset.univ.erase v),
              if f u.1 = f v then ∏ j : Fin (r + 2), x (f j) else 0 :=
            Finset.sum_congr rfl fun f _ ↦ by
              rw [Finset.sum_filter, Fintype.sum_prod_type_right]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_coe_sort (Finset.univ.erase v)
                (fun u ↦ if f u = f v then ∏ j : Fin (r + 2), x (f j) else 0),
                ← Finset.sum_filter, ← Finset.sum_filter]
              exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
        _ = ∑ v : Fin (r + 2), ∑ u : ↥(Finset.univ.erase v),
              ∑ f ∈ S.filter (fun f ↦ f u.1 = f v), ∏ j : Fin (r + 2), x (f j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter ..).symm
    have hfix (v : Fin (r + 2)) (u : ↥(Finset.univ.erase v)) :
        ∑ f ∈ S.filter (fun f ↦ f u.1 = f v), ∏ j : Fin (r + 2), x (f j) =
          ∑ g ∈ Finset.univ.filter
            (fun g : ↥(Finset.univ.erase v) → ι ↦ (Finset.univ.image g).card = r + 1),
            x (g u) * ∏ w : ↥(Finset.univ.erase v), x (g w) := by
      refine (Finset.sum_bij (fun (g : ↥(Finset.univ.erase v) → ι) _ w ↦
          if hw : w = v then g u else g ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩)
        ?_ ?_ ?_ ?_).symm
      · intro g hg
        have him : Finset.univ.image (fun w ↦
            if hw : w = v then g u else g ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩) =
            Finset.univ.image g := by
          ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨w.1, by simp [(Finset.mem_erase.mp w.2).1, hw]⟩⟩
          split_ifs at hw with h
          · exact ⟨u, hw⟩
          · exact ⟨⟨w, Finset.mem_erase.mpr ⟨h, Finset.mem_univ w⟩⟩, hw⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, him,
          (Finset.mem_filter.mp hg).2, (Finset.mem_erase.mp u.2).1, ↓reduceDIte]
      · intro g₁ _ g₂ _ h; ext w; simpa [(Finset.mem_erase.mp w.2).1] using congrFun h w.1
      · intro f hf; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        let g : ↥(Finset.univ.erase v) → ι := fun w ↦ f w.1
        have him : Finset.univ.image g = Finset.univ.image f := by
          ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
          refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, hw⟩, fun ⟨w, hw⟩ ↦ ?_⟩
          by_cases hwv : w = v
          · rw [hwv] at hw; exact ⟨u, hf.2.trans hw⟩
          · exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩⟩, hw⟩
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him.symm ▸ hf.1⟩, ?_⟩
        ext w; split_ifs with hwv <;> [exact hwv ▸ hf.2; rfl]
      · intro g _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        simp only [↓reduceDIte]; congr 1
        rw [← Finset.prod_coe_sort (Finset.univ.erase v) (fun w ↦
          x (if hw : w = v then g u else g ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩))]
        exact Finset.prod_congr rfl fun w _ ↦ by simp [(Finset.mem_erase.mp w.2).1]
    have hvsum (v : Fin (r + 2)) :
        ∑ u : ↥(Finset.univ.erase v),
          ∑ f ∈ S.filter (fun f ↦ f u.1 = f v), ∏ j : Fin (r + 2), x (f j) =
          ((r + 1).factorial : R) *
            ∑ t ∈ (Finset.univ : Finset ι).powersetCard (r + 1),
              (∑ c ∈ t, x c) * ∏ c ∈ t, x c := by
      simp_rw [hfix v]; rw [Finset.sum_comm]
      have hcard_ev : Fintype.card ↥(Finset.univ.erase v) = r + 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin]; omega
      rw [← sum_card_image_eq_card_domain hcard_ev (fun t ↦ (∑ c ∈ t, x c) * ∏ c ∈ t, x c)]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [← Finset.sum_mul]
      have hinj : Set.InjOn g (Finset.univ : Finset ↥(Finset.univ.erase v)) :=
        Finset.card_image_iff.mp (by rw [(Finset.mem_filter.mp hg).2, Finset.card_univ, hcard_ev])
      rw [Finset.sum_image hinj, Finset.prod_image hinj]
    rw [h2, Finset.sum_congr rfl fun v _ ↦ hvsum v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ,
      sum_powersetCard_pred hm]
    congr 1
    have hrewrite (a : ι) : (∑ c ∈ Finset.univ.erase a, x c) * ∏ c ∈ Finset.univ.erase a, x c =
        chernClass x 1 * ∏ c ∈ Finset.univ.erase a, x c - chernClass x (r + 2) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), ← chernClass_one_eq_sum, sub_mul,
        Finset.mul_prod_erase Finset.univ x (Finset.mem_univ a), ← topChernClass_def,
        ← hm, chernClass_card]
    rw [Finset.sum_congr rfl fun a _ ↦ hrewrite a, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_powersetCard_pred hm (φ := fun t ↦ ∏ c ∈ t, x c), ← chernClass_eq_sum_powersetCard,
      Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]

end CombinatorialHelpers

section BorelSerre

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Integral Borel–Serre identity: for any $p \le n = |\iota|$,
$\sum_{i=0}^n (-1)^i \mathrm{ch}_p^{\mathrm{pow}}(\Lambda^i x) =
\mathbf{1}_{p = n}\, n!\, c_n(-x)$. -/
theorem sum_neg_one_pow_chernCharPow_exteriorChernRoots {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) {p : ℕ} (hp : p ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernCharPow (exteriorChernRoots x i) p =
      if p = n then (n.factorial : R) * chernClass (-x) n else 0 := by
  classical
  rw [sum_weight_mul_chernCharPow_exterior hn (fun i ↦ (-1 : R) ^ i) x p]
  have hterm (f : Fin p → ι) :
      (∏ j : Fin p, x (f j)) *
        ∑ j ∈ Finset.range (n - (Finset.univ.image f).card + 1),
          (-1 : R) ^ ((Finset.univ.image f).card + j) *
            ((n - (Finset.univ.image f).card).choose j : R) =
      if (Finset.univ.image f).card = n then (-1 : R) ^ n * ∏ j : Fin p, x (f j) else 0 := by
    set k := (Finset.univ.image f).card
    have hkn : k ≤ n := hn ▸ Finset.card_le_univ _
    have hsum : ∑ j ∈ Finset.range (n - k + 1), (-1 : R) ^ (k + j) * ((n - k).choose j : R) =
        (-1 : R) ^ k * ∑ j ∈ Finset.range (n - k + 1), (-1 : R) ^ j * ((n - k).choose j : R) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add, mul_assoc]
    rw [hsum, ring_alternating_sum_range_choose]
    by_cases hk : k = n
    · subst hk; simp [mul_comm]
    · simp [hk, show n - k ≠ 0 by omega]
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f]
  split_ifs with hpn
  · subst hpn
    rw [← Finset.sum_filter, ← Finset.mul_sum, sum_prod_card_image_eq (Fintype.card_fin p) x,
      chernClass_neg]; ring
  · refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hlt : (Finset.univ.image f).card < n :=
      (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])).trans_lt
        (lt_of_le_of_ne hp hpn)
    simp [hlt.ne]

/-- Sub-rank vanishing of the Borel–Serre alternating exterior power-sum character ($p < n$). -/
theorem sum_neg_one_pow_chernCharPow_exteriorChernRoots_of_lt {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) {p : ℕ} (hp : p < n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernCharPow (exteriorChernRoots x i) p = 0 := by
  rw [sum_neg_one_pow_chernCharPow_exteriorChernRoots hn x hp.le]; simp [hp.ne]

/-- Top-degree integral Borel–Serre identity:
$\sum_{i=0}^n (-1)^i \mathrm{ch}_n^{\mathrm{pow}}(\Lambda^i x) = (-1)^n n!\, c_{\mathrm{top}}(x)$.
-/
theorem sum_neg_one_pow_chernCharPow_exteriorChernRoots_top {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernCharPow (exteriorChernRoots x i) n =
      (-1 : R) ^ n * (n.factorial : R) * topChernClass x := by
  rw [sum_neg_one_pow_chernCharPow_exteriorChernRoots hn x le_rfl, ite_eq_left rfl,
    chernClass_neg, ← hn, chernClass_card, hn]; ring

/-- Rational Borel–Serre identity over a commutative $\mathbb{Q}$-algebra $R$: for $p \le n$,
$\sum_{i=0}^n (-1)^i \mathrm{ch}_p(\Lambda^i x) = \mathbf{1}_{p = n}\, c_n(-x)$. -/
theorem sum_neg_one_pow_chernChar_exteriorChernRoots [Algebra ℚ R] {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {p : ℕ} (hp : p ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernChar (exteriorChernRoots x i) p =
      if p = n then chernClass (-x) n else 0 := by
  simp_rw [chernChar_def, mul_smul_comm, ← Finset.smul_sum,
    sum_neg_one_pow_chernCharPow_exteriorChernRoots hn x hp]
  split_ifs with hpn
  · subst hpn
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), map_one, one_mul]
  · simp

/-- Sub-rank vanishing of the rational Borel–Serre sum for $p < |\iota|$. -/
theorem sum_neg_one_pow_chernChar_exteriorChernRoots_of_lt [Algebra ℚ R] {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {p : ℕ} (hp : p < n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernChar (exteriorChernRoots x i) p = 0 := by
  rw [sum_neg_one_pow_chernChar_exteriorChernRoots hn x hp.le]; simp [hp.ne]

/-- Top-degree rational Borel–Serre identity:
$\sum_{i=0}^n (-1)^i \mathrm{ch}_n(\Lambda^i x) = c_n(-x)$. -/
theorem sum_neg_one_pow_chernChar_exteriorChernRoots_top [Algebra ℚ R] {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernChar (exteriorChernRoots x i) n =
      chernClass (-x) n := by
  rw [sum_neg_one_pow_chernChar_exteriorChernRoots hn x le_rfl]; simp

end BorelSerre

section IndexWeightedExteriorChern

variable {ι R : Type*} [Fintype ι] [CommRing R]

private lemma sum_index_neg_one_pow_chernCharPow_expand [DecidableEq ι] {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) (p : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernCharPow (exteriorChernRoots x i) p =
      ∑ f : Fin p → ι, (∏ j : Fin p, x (f j)) *
        (if (Finset.univ.image f).card = n then (-1 : R) ^ n * (n : R)
         else if (Finset.univ.image f).card + 1 = n then (-1 : R) ^ n else 0) := by
  rw [sum_weight_mul_chernCharPow_exterior hn (fun i ↦ (-1 : R) ^ i * (i : R)) x p]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  set k := (Finset.univ.image f).card
  have hkn : k ≤ n := hn ▸ Finset.card_le_univ _
  have hsum : ∑ j ∈ Finset.range (n - k + 1),
      (-1 : R) ^ (k + j) * ((k + j : ℕ) : R) * ((n - k).choose j : R) =
      (-1 : R) ^ k * ∑ j ∈ Finset.range (n - k + 1),
        (-1 : R) ^ j * ((k + j : ℕ) : R) * ((n - k).choose j : R) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
  rw [hsum, ring_sum_neg_one_pow_add_mul_choose]
  by_cases h1 : k = n
  · subst h1; simp
  · by_cases h2 : k + 1 = n
    · subst h2; simp [pow_succ]
    · simp [h1, h2, show n - k ≠ 0 by omega, show n - k ≠ 1 by omega]

/-- Index-weighted exterior power-sum vanishing in low degrees $p + 2 \le n$. -/
theorem sum_index_neg_one_pow_chernCharPow_exterior_of_add_two_le {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {p : ℕ} (hp : p + 2 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernCharPow (exteriorChernRoots x i) p = 0 := by
  classical
  rw [sum_index_neg_one_pow_chernCharPow_expand hn x p]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hle : (Finset.univ.image f).card ≤ p :=
    Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  simp [show (Finset.univ.image f).card ≠ n by omega,
    show (Finset.univ.image f).card + 1 ≠ n by omega]

/-- Index-weighted exterior power-sum identity at $p + 1 = n$:
$\sum_{i=0}^n (-1)^i i\, \mathrm{ch}_{n-1}^{\mathrm{pow}}(\Lambda^i x) =
(-1)^n (n - 1)!\, c_{n-1}(x)$. -/
theorem sum_index_neg_one_pow_chernCharPow_exterior_of_add_one_eq {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {p : ℕ} (hp : p + 1 = n) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernCharPow (exteriorChernRoots x i) p =
      (-1 : R) ^ n * ((n - 1).factorial : R) * chernClass x (n - 1) := by
  classical
  subst hp
  rw [sum_index_neg_one_pow_chernCharPow_expand hn x p]
  have hterm (f : Fin p → ι) :
      (∏ j : Fin p, x (f j)) *
        (if (Finset.univ.image f).card = p + 1 then (-1 : R) ^ (p + 1) * ((p + 1 : ℕ) : R)
         else if (Finset.univ.image f).card + 1 = p + 1 then (-1 : R) ^ (p + 1) else 0) =
      if (Finset.univ.image f).card = p then (-1 : R) ^ (p + 1) * ∏ j : Fin p, x (f j) else 0 := by
    have hle : (Finset.univ.image f).card ≤ p :=
      Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_prod_card_image_eq (Fintype.card_fin p) x, Nat.add_sub_cancel]; ring

/-- Index-weighted exterior power-sum identity at degree $p = n$:
$2 \sum_{i=0}^n (-1)^i i\, \mathrm{ch}_n^{\mathrm{pow}}(\Lambda^i x) =
(-1)^n n!\, (c_1(x) c_{n-1}(x) + n c_n(x))$. -/
theorem two_mul_sum_index_neg_one_pow_chernCharPow_exterior {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) :
    2 * ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernCharPow (exteriorChernRoots x i) n =
      (-1 : R) ^ n * (n.factorial : R) *
        (chernClass x 1 * chernClass x (n - 1) + (n : R) * chernClass x n) := by
  classical
  rcases n with _ | m
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [chernClass_eq_sum_powersetCard, Finset.powersetCard_one]
  · rw [sum_index_neg_one_pow_chernCharPow_expand hn x (m + 1)]
    have hterm (f : Fin (m + 1) → ι) :
        (∏ j : Fin (m + 1), x (f j)) *
          (if (Finset.univ.image f).card = m + 1 then (-1 : R) ^ (m + 1) * ((m + 1 : ℕ) : R)
           else if (Finset.univ.image f).card + 1 = m + 1 then (-1 : R) ^ (m + 1) else 0) =
        (if (Finset.univ.image f).card = m + 1
         then (-1 : R) ^ (m + 1) * ((m + 1 : ℕ) : R) * ∏ j : Fin (m + 1), x (f j) else 0) +
        (if (Finset.univ.image f).card = m
         then (-1 : R) ^ (m + 1) * ∏ j : Fin (m + 1), x (f j) else 0) := by
      split_ifs <;> simp_all <;> ring
    rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
      sum_prod_card_image_eq (Fintype.card_fin (m + 1)) x]
    set T := ∑ f ∈ Finset.univ.filter
      (fun f : Fin (m + 1) → ι ↦ (Finset.univ.image f).card = m), ∏ j : Fin (m + 1), x (f j)
    rw [show 2 * ((-1 : R) ^ (m + 1) * T) = (-1 : R) ^ (m + 1) * (2 * T) by ring,
      two_mul_sum_prod_card_image_eq_pred hn x, Nat.add_sub_cancel]; ring

/-- Index-weighted rational exterior Chern character vanishing for $p + 2 \le n$. -/
theorem sum_index_neg_one_pow_chernChar_exterior_of_add_two_le [Algebra ℚ R] {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {p : ℕ} (hp : p + 2 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernChar (exteriorChernRoots x i) p = 0 := by
  simp_rw [chernChar_def, mul_smul_comm, ← Finset.smul_sum,
    sum_index_neg_one_pow_chernCharPow_exterior_of_add_two_le hn x hp, smul_zero]

/-- Index-weighted rational exterior Chern character at $p + 1 = n$:
$\sum_{i=0}^n (-1)^i i\, \mathrm{ch}_{n-1}(\Lambda^i x) = (-1)^n c_{n-1}(x)$. -/
theorem sum_index_neg_one_pow_chernChar_exterior_of_add_one_eq [Algebra ℚ R] {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {p : ℕ} (hp : p + 1 = n) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernChar (exteriorChernRoots x i) p =
      (-1 : R) ^ n * chernClass x (n - 1) := by
  simp_rw [chernChar_def, mul_smul_comm, ← Finset.smul_sum,
    sum_index_neg_one_pow_chernCharPow_exterior_of_add_one_eq hn x hp]
  have hpn : p = n - 1 := by omega
  rw [← hpn, Algebra.smul_def, ← mul_assoc, mul_left_comm _ ((-1 : R) ^ n),
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), map_one, mul_one]

/-- Index-weighted rational exterior Chern character at degree $p = n$:
$\sum_{i=0}^n (-1)^i i\, \mathrm{ch}_n(\Lambda^i x) =
\frac{(-1)^n}{2} (c_1(x) c_{n-1}(x) + n c_n(x))$. -/
theorem sum_index_neg_one_pow_chernChar_exterior [Algebra ℚ R] {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernChar (exteriorChernRoots x i) n =
      (1 / 2 : ℚ) •
        ((-1 : R) ^ n * (chernClass x 1 * chernClass x (n - 1) + (n : R) * chernClass x n)) := by
  have h2 := two_mul_sum_index_neg_one_pow_chernCharPow_exterior hn x
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hfac : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  simp_rw [chernChar_def, mul_smul_comm, ← Finset.smul_sum, Algebra.smul_def]
  set S := ∑ i ∈ Finset.range (n + 1),
    (-1 : R) ^ i * (i : R) * chernCharPow (exteriorChernRoots x i) n
  calc algebraMap ℚ R (n.factorial : ℚ)⁻¹ * S
    _ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * S) := by
        rw [hhalf, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (2 * S)) := by ring
    _ = algebraMap ℚ R (1 / 2 : ℚ) * ((algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R)) *
          ((-1 : R) ^ n * (chernClass x 1 * chernClass x (n - 1) + (n : R) * chernClass x n))) := by
        rw [h2]; ring
    _ = algebraMap ℚ R (1 / 2 : ℚ) *
          ((-1 : R) ^ n * (chernClass x 1 * chernClass x (n - 1) + (n : R) * chernClass x n)) := by
        rw [hfac, one_mul]

end IndexWeightedExteriorChern

section TwistedExteriorSum

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Index-reindexing identity for twisted alternating sums: for any $A : \mathbb{N} \to R$ and
$c \in R$,
$\sum_{i=0}^{n+1} (-1)^{i+1} i \bigl([i \ne 0] A_{i-1} c + [i \ne n+1] A_i\bigr) =
\sum_{i=0}^n (-1)^i A_i + (c - 1) \sum_{i=0}^n (-1)^i (i + 1) A_i$. -/
theorem sum_neg_one_pow_succ_mul_twisted_step (n : ℕ) (A : ℕ → R) (c : R) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else A (i - 1) * c) + (if i = n + 1 then 0 else A i)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * A i +
        (c - 1) * ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (i + 1 : R) * A i := by
  have hleft : ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        (if i = 0 then 0 else A (i - 1) * c) =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (i + 1 : R) * A i * c := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, ↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ, pow_succ]; push_cast; ring
  have hright : ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        (if i = n + 1 then 0 else A i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (i + 1) * (i : R) * A i := by
    rw [Finset.sum_range_succ]; simp only [↓reduceIte, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).ne]
  simp_rw [mul_add, Finset.sum_add_distrib, hleft, hright, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring

/-- Chern class of adding a single line-bundle root $\omega$ to $y : \iota \to R$ ($k \ge 1$):
$c_k(\omega \oplus y) = c_k(y) + \omega \, c_{k-1}(y)$. -/
theorem chernClass_sumElim_unit {k : ℕ} (hk : 1 ≤ k) (ω : R) (y : ι → R) :
    chernClass (Sum.elim (fun _ : Unit ↦ ω) y) k = chernClass y k + ω * chernClass y (k - 1) := by
  rw [chernClass_sumElim, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ chernClass (fun _ : Unit ↦ ω) a * chernClass y b)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ a ∈ Finset.range m, chernClass (fun _ : Unit ↦ ω) (a + 2) *
        chernClass y (m + 1 - (a + 2)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [chernClass_eq_zero_of_card_lt (k := a + 2) _ (by simp), zero_mul]
  have hc1 : chernClass (fun _ : Unit ↦ ω) 1 = ω := by
    rw [chernClass_one, firstChernClass_def, Fintype.sum_unique]
  rw [hrest, zero_add, chernClass_zero, hc1, one_mul, Nat.sub_zero, Nat.add_sub_cancel, add_comm]

/-- Rational Chern character of tensoring $y$ with a line bundle root $a$. -/
theorem chernChar_tensorRoots_unit [Algebra ℚ R] (y : ι → R) (a : R) (p : ℕ) :
    chernChar (tensorRoots y (fun _ : Unit ↦ a)) p =
      ∑ q ∈ Finset.antidiagonal p, chernChar y q.1 * (((q.2.factorial : ℚ)⁻¹ : ℚ) • a ^ q.2) := by
  rw [chernChar_tensorRoots]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [chernChar_def, chernCharPow_def]

private lemma sum_neg_one_pow_succ_mul_chernCharPow_exterior_of_lt {n : ℕ}
    (hn : Fintype.card ι = n) (x : ι → R) {a : ℕ} (ha : a < n) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i + 1 : R) * chernCharPow (exteriorChernRoots x i) a =
      if a + 1 = n then (-1 : R) ^ n * ((n - 1).factorial : R) * chernClass x (n - 1) else 0 := by
  have hsplit : ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i + 1 : R) * chernCharPow (exteriorChernRoots x i) a =
      (∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (i : R) * chernCharPow (exteriorChernRoots x i) a) +
      (∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * chernCharPow (exteriorChernRoots x i) a) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_neg_one_pow_chernCharPow_exteriorChernRoots_of_lt hn x ha, add_zero]
  split_ifs with ha1
  · exact sum_index_neg_one_pow_chernCharPow_exterior_of_add_one_eq hn x ha1
  · exact sum_index_neg_one_pow_chernCharPow_exterior_of_add_two_le hn x (by omega)

/-- Integral line-bundle twisted exterior alternating sum in degree $p \le n$:
$\sum_{i=0}^{n+1} (-1)^{i+1} i \bigl([i \ne 0]\mathrm{ch}_p^{\mathrm{pow}}(\Lambda^{i-1} x \otimes
(-\omega)) + [i \ne n+1]\mathrm{ch}_p^{\mathrm{pow}}(\Lambda^i x)\bigr) =
\mathbf{1}_{p = n}\, n!\, c_n(\omega \oplus (-x))$. -/
theorem sum_twisted_exterior_chernCharPow {n : ℕ} (hn : Fintype.card ι = n) (x : ι → R) (ω : R)
    {p : ℕ} (hp : p ≤ n) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else
          chernCharPow (tensorRoots (exteriorChernRoots x (i - 1)) (fun _ : Unit ↦ -ω)) p) +
         (if i = n + 1 then 0 else chernCharPow (exteriorChernRoots x i) p)) =
      if p = n then (n.factorial : R) * chernClass (Sum.elim (fun _ : Unit ↦ ω) (-x)) n else 0 := by
  let A : ℕ → ℕ → R := fun i m ↦ chernCharPow (exteriorChernRoots x i) m
  have htensor (i : ℕ) :
      chernCharPow (tensorRoots (exteriorChernRoots x (i - 1)) (fun _ : Unit ↦ -ω)) p =
        A (i - 1) p + ∑ m ∈ Finset.range p, (p.choose m : R) * A (i - 1) m * (-ω) ^ (p - m) := by
    rw [chernCharPow_tensorRoots, Finset.sum_range_succ, add_comm]; simp [chernCharPow_def, A]
  have hterm (i : ℕ) :
      (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else
          chernCharPow (tensorRoots (exteriorChernRoots x (i - 1)) (fun _ : Unit ↦ -ω)) p) +
         (if i = n + 1 then 0 else A i p)) =
      (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else A (i - 1) p * 1) + (if i = n + 1 then 0 else A i p)) +
      if i = 0 then 0 else
        ∑ m ∈ Finset.range p, (p.choose m : R) * (-ω) ^ (p - m) *
          ((-1 : R) ^ (i + 1) * (i : R) * A (i - 1) m) := by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp only [hi0, ↓reduceIte, htensor i, mul_one]
      have hsum : (-1 : R) ^ (i + 1) * (i : R) * ∑ m ∈ Finset.range p, (p.choose m : R) *
            A (i - 1) m * (-ω) ^ (p - m) =
          ∑ m ∈ Finset.range p, (p.choose m : R) * (-ω) ^ (p - m) *
            ((-1 : R) ^ (i + 1) * (i : R) * A (i - 1) m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hsum]; ring
  have htail : ∑ i ∈ Finset.range (n + 2),
        (if i = 0 then 0 else ∑ m ∈ Finset.range p,
          (p.choose m : R) * (-ω) ^ (p - m) * ((-1 : R) ^ (i + 1) * (i : R) * A (i - 1) m)) =
      ∑ m ∈ Finset.range p, (p.choose m : R) * (-ω) ^ (p - m) *
        ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (i + 1 : R) * A i m := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Nat.add_sub_cancel, pow_succ, pow_succ]; push_cast; ring
  have hbase := sum_neg_one_pow_succ_mul_twisted_step n (fun i ↦ A i p) (1 : R)
  rw [sub_self, zero_mul, add_zero] at hbase
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, hbase, htail,
    sum_neg_one_pow_chernCharPow_exteriorChernRoots hn x hp]
  have htail_term (m : ℕ) (hm : m ∈ Finset.range p) :
      (p.choose m : R) * (-ω) ^ (p - m) *
        ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (i + 1 : R) * A i m =
      if m + 1 = n then
        (p.choose m : R) * (-ω) ^ (p - m) *
          ((-1 : R) ^ n * ((n - 1).factorial : R) * chernClass x (n - 1)) else 0 := by
    rw [sum_neg_one_pow_succ_mul_chernCharPow_exterior_of_lt hn x
      (lt_of_lt_of_le (Finset.mem_range.mp hm) hp)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl htail_term]
  split_ifs with hpn
  · subst hpn
    rcases p with _ | q
    · simp
    · rw [Finset.sum_eq_single q (fun m _ hmne ↦ by simp [hmne]) (by simp), ite_eq_left rfl,
        Nat.add_sub_cancel, show q + 1 - q = 1 by omega, Nat.choose_succ_self_right, pow_one,
        chernClass_sumElim_unit (by omega), Nat.add_sub_cancel, mul_add]
      congr 1
      have hcneg : (-1 : R) ^ (q + 1) * chernClass x q = -chernClass (-x) q := by
        rw [chernClass_neg, pow_succ]; ring
      have hfac : ((q + 1 : ℕ) : R) * (q.factorial : R) = ((q + 1).factorial : R) := by
        rw [← Nat.cast_mul, Nat.factorial_succ]
      calc ((q + 1 : ℕ) : R) * -ω * ((-1 : R) ^ (q + 1) * (q.factorial : R) * chernClass x q)
        _ = -ω * (((q + 1 : ℕ) : R) * (q.factorial : R)) * ((-1 : R) ^ (q + 1) * chernClass x q) :=
            by ring
        _ = -ω * ((q + 1).factorial : R) * -chernClass (-x) q := by rw [hfac, hcneg]
        _ = ((q + 1).factorial : R) * (ω * chernClass (-x) q) := by ring
  · rw [Finset.sum_eq_zero, add_zero]
    intro m hm; have hmp := Finset.mem_range.mp hm; simp [show m + 1 ≠ n by omega]

/-- Rational line-bundle twisted exterior alternating sum for $p \le n$:
$\sum_{i=0}^{n+1} (-1)^{i+1} i \bigl([i \ne 0] (\mathrm{Ch}(\Lambda^{i-1} x) \mathrm{Ch}(-\omega))_p
+ [i \ne n+1] \mathrm{ch}_p(\Lambda^i x)\bigr) = \mathbf{1}_{p = n}\, c_n(\omega \oplus (-x))$. -/
theorem sum_twisted_exterior_chernChar [Algebra ℚ R] {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) (ω : R) {p : ℕ} (hp : p ≤ n) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else ∑ q ∈ Finset.antidiagonal p,
            chernChar (exteriorChernRoots x (i - 1)) q.1 *
              (((q.2.factorial : ℚ)⁻¹ : ℚ) • (-ω) ^ q.2)) +
         (if i = n + 1 then 0 else chernChar (exteriorChernRoots x i) p)) =
      if p = n then chernClass (Sum.elim (fun _ : Unit ↦ ω) (-x)) n else 0 := by
  have hterm (i : ℕ) :
      ((if i = 0 then 0 else ∑ q ∈ Finset.antidiagonal p,
          chernChar (exteriorChernRoots x (i - 1)) q.1 *
            (((q.2.factorial : ℚ)⁻¹ : ℚ) • (-ω) ^ q.2)) +
       (if i = n + 1 then 0 else chernChar (exteriorChernRoots x i) p)) =
      ((p.factorial : ℚ)⁻¹ : ℚ) •
        ((if i = 0 then 0 else
          chernCharPow (tensorRoots (exteriorChernRoots x (i - 1)) (fun _ : Unit ↦ -ω)) p) +
         (if i = n + 1 then 0 else chernCharPow (exteriorChernRoots x i) p)) := by
    rw [← chernChar_tensorRoots_unit, chernChar_def, chernChar_def]
    split_ifs <;> simp [smul_add]
  simp_rw [hterm, mul_smul_comm, ← Finset.smul_sum, sum_twisted_exterior_chernCharPow hn x ω hp]
  split_ifs with hpn
  · subst hpn
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), map_one, one_mul]
  · simp

/-- Sub-rank vanishing of the rational line-bundle twisted exterior sum for $p < n$. -/
theorem sum_twisted_exterior_chernChar_of_lt [Algebra ℚ R] {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) (ω : R) {p : ℕ} (hp : p < n) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else ∑ q ∈ Finset.antidiagonal p,
            chernChar (exteriorChernRoots x (i - 1)) q.1 *
              (((q.2.factorial : ℚ)⁻¹ : ℚ) • (-ω) ^ q.2)) +
         (if i = n + 1 then 0 else chernChar (exteriorChernRoots x i) p)) = 0 := by
  rw [sum_twisted_exterior_chernChar hn x ω hp.le]; simp [hp.ne]

/-- Top-degree rational line-bundle twisted exterior sum: equals $c_n(\omega \oplus (-x))$. -/
theorem sum_twisted_exterior_chernChar_top [Algebra ℚ R] {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) (ω : R) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else ∑ q ∈ Finset.antidiagonal n,
            chernChar (exteriorChernRoots x (i - 1)) q.1 *
              (((q.2.factorial : ℚ)⁻¹ : ℚ) • (-ω) ^ q.2)) +
         (if i = n + 1 then 0 else chernChar (exteriorChernRoots x i) n)) =
      chernClass (Sum.elim (fun _ : Unit ↦ ω) (-x)) n := by
  rw [sum_twisted_exterior_chernChar hn x ω le_rfl]; simp

/-- Top-degree rational line-bundle twisted exterior sum ($n \ge 1$):
equals $c_n(-x) + \omega\, c_{n-1}(-x)$. -/
theorem sum_twisted_exterior_chernChar_top_of_pos [Algebra ℚ R] {n : ℕ} (hn1 : 1 ≤ n)
    (hn : Fintype.card ι = n) (x : ι → R) (ω : R) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else ∑ q ∈ Finset.antidiagonal n,
            chernChar (exteriorChernRoots x (i - 1)) q.1 *
              (((q.2.factorial : ℚ)⁻¹ : ℚ) • (-ω) ^ q.2)) +
         (if i = n + 1 then 0 else chernChar (exteriorChernRoots x i) n)) =
      chernClass (-x) n + ω * chernClass (-x) (n - 1) := by
  rw [sum_twisted_exterior_chernChar_top hn x ω, chernClass_sumElim_unit hn1]

end TwistedExteriorSum

section Witnesses

/-- Non-vacuity witness over any nontrivial commutative ring $R$: the rank-$1$ Borel–Serre sum
at $x = (1)$ evaluates to $-1 \ne 0$. -/
theorem exists_borelSerre_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x : Fin 1 → R,
      (∑ i ∈ Finset.range 2, (-1 : R) ^ i * chernCharPow (exteriorChernRoots x i) 1) ≠ 0 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [sum_neg_one_pow_chernCharPow_exteriorChernRoots_top (Fintype.card_fin 1)]
  simp [topChernClass_def]

/-- Non-vacuity witness over any nontrivial commutative ring $R$: the rank-$1$ twisted exterior
sum at $x = (1)$, $\omega = 2$ evaluates to $1 \ne 0$. -/
theorem exists_twisted_exterior_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (x : Fin 1 → R) (ω : R),
      (∑ i ∈ Finset.range 3, (-1 : R) ^ (i + 1) * (i : R) *
        ((if i = 0 then 0 else
          chernCharPow (tensorRoots (exteriorChernRoots x (i - 1)) (fun _ : Unit ↦ -ω)) 1) +
         (if i = 2 then 0 else chernCharPow (exteriorChernRoots x i) 1))) ≠ 0 := by
  refine ⟨fun _ ↦ 1, 2, ?_⟩
  rw [sum_twisted_exterior_chernCharPow (Fintype.card_fin 1) _ 2 le_rfl, ite_eq_left rfl,
    chernClass_sumElim_unit le_rfl, chernClass_neg, chernClass_neg, chernClass_zero, chernClass_one,
    firstChernClass_def]
  simp; ring_nf; exact one_ne_zero

/-- Sign-separation witness for `sum_neg_one_pow_succ_mul_twisted_step` at $n = 0$, $c = 2$,
$A_i = 1$: the identity evaluates to $2$, whereas replacing $(-1)^i(i+1)$ by $(-1)^{i+1}(i+1)$
in the second sum gives $0 \ne 2$. -/
theorem twisted_step_sign_separation_int :
    let A : ℕ → ℤ := fun _ ↦ 1
    let c : ℤ := 2
    let lhs := ∑ i ∈ Finset.range 2, (-1 : ℤ) ^ (i + 1) * (i : ℤ) *
      ((if i = 0 then 0 else A (i - 1) * c) + (if i = 1 then 0 else A i))
    let expectedRhs := ∑ i ∈ Finset.range 1, (-1 : ℤ) ^ i * A i +
      (c - 1) * ∑ i ∈ Finset.range 1, (-1 : ℤ) ^ i * (i + 1 : ℤ) * A i
    let flippedRhs := ∑ i ∈ Finset.range 1, (-1 : ℤ) ^ i * A i +
      (c - 1) * ∑ i ∈ Finset.range 1, (-1 : ℤ) ^ (i + 1) * (i + 1 : ℤ) * A i
    lhs = 2 ∧ expectedRhs = lhs ∧ flippedRhs = 0 ∧ flippedRhs ≠ lhs := by
  refine ⟨by simp [Finset.sum_range_succ], ?_, by simp, by simp [Finset.sum_range_succ]⟩
  exact (sum_neg_one_pow_succ_mul_twisted_step 0 (fun _ ↦ (1 : ℤ)) 2).symm

/-- Sign-separation witness for `two_mul_sum_index_neg_one_pow_chernCharPow_exterior` and
`sum_index_neg_one_pow_chernChar_exterior` at $n = 2$, $x = (1, 1) : \mathrm{Fin}\,2 \to
\mathbb{Q}$: the power-sum identity evaluates to $6$ (resp. $3$ in rational `chernChar` form),
whereas replacing $(-1)^n(c_1 c_{n-1} + n c_n)$ with $(-1)^{n+1}(c_1 c_{n-1} - 3 n c_n)$ gives
$2 \ne 6$ (resp. $1 \ne 3$). -/
theorem index_weighted_exterior_sign_separation_rat :
    let x : Fin 2 → ℚ := ![1, 1]
    let lhsPow := ∑ i ∈ Finset.range 3, (-1 : ℚ) ^ i * (i : ℚ) *
      chernCharPow (exteriorChernRoots x i) 2
    let expectedPow := ((1 / 2 : ℚ) * (-1 : ℚ) ^ 2 * ((2 : ℕ).factorial : ℚ)) *
      (chernClass x 1 * chernClass x 1 + 2 * chernClass x 2)
    let flippedPow := ((1 / 2 : ℚ) * (-1 : ℚ) ^ 3 * ((2 : ℕ).factorial : ℚ)) *
      (chernClass x 1 * chernClass x 1 - 3 * 2 * chernClass x 2)
    let lhsCh := ∑ i ∈ Finset.range 3, (-1 : ℚ) ^ i * (i : ℚ) *
      chernChar (exteriorChernRoots x i) 2
    let expectedCh := (1 / 2 : ℚ) • ((-1 : ℚ) ^ 2 *
      (chernClass x 1 * chernClass x 1 + 2 * chernClass x 2))
    let flippedCh := ((-1 : ℚ) ^ 3 / 2) *
      (chernClass x 1 * chernClass x 1 - 3 * 2 * chernClass x 2)
    lhsPow = 6 ∧ expectedPow = 6 ∧ flippedPow = 2 ∧ flippedPow ≠ lhsPow ∧
      lhsCh = 3 ∧ expectedCh = 3 ∧ flippedCh = 1 ∧ flippedCh ≠ lhsCh := by
  dsimp only
  set x : Fin 2 → ℚ := ![1, 1]
  have hc1 : chernClass x 1 = 2 := by
    rw [chernClass_one, firstChernClass_def, Fin.sum_univ_two]; norm_num [x]
  have hc2 : chernClass x 2 = 1 := by
    simpa [topChernClass_def, Fin.prod_univ_two, x] using chernClass_card x
  have h2 := two_mul_sum_index_neg_one_pow_chernCharPow_exterior (Fintype.card_fin 2) x
  have hlhsPow : ∑ i ∈ Finset.range 3, (-1 : ℚ) ^ i * (i : ℚ) *
      chernCharPow (exteriorChernRoots x i) 2 = 6 := by
    rw [hc1, hc2] at h2; norm_num at h2; linarith
  have hch := sum_index_neg_one_pow_chernChar_exterior (Fintype.card_fin 2) x
  have hlhsCh : ∑ i ∈ Finset.range 3, (-1 : ℚ) ^ i * (i : ℚ) *
      chernChar (exteriorChernRoots x i) 2 = 3 := by
    rw [hc1, hc2] at hch; norm_num at hch; exact hch
  rw [hlhsPow, hlhsCh, hc1, hc2]; norm_num

end Witnesses

end AlgebraicTopology
