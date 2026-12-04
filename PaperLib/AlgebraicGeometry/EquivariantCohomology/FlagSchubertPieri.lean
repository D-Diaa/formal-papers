module

public import PaperLib.AlgebraicGeometry.EquivariantCohomology.FlagSchubertPushforward

import Mathlib.LinearAlgebra.Lagrange

/-!
# Projective Pieri Residue Calculus and Graham Positivity

The Li–Ravikumar projective residue formula for intersections of $T$-invariant coordinate
subspaces in $\mathbb{P}^{n - 1}$, its push-pull evaluation along
$G(m, n) \xleftarrow{\pi} \mathrm{Fl}(1, m; n) \xrightarrow{\psi} \mathbb{P}^{n - 1}$,
the Pascal recurrence for Pieri residue polynomials $P_{a, b, q}$, homogeneity, Graham positivity,
non-vanishing, and concrete positive/negative witnesses.

## Main declarations

- **Pieri residue polynomials**:
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_def`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_empty`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_eq_zero_of_card_ne`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_zero`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_singleton`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_pascal`.
- **Lagrange vanishing and Li–Ravikumar projective residue theorem**:
  `AlgebraicGeometry.EquivariantFlag.sum_inv_prod_X_sub_X_eq_zero`,
  `AlgebraicGeometry.EquivariantFlag.sum_prod_div_prod_eq_pieriResiduePoly`,
  `AlgebraicGeometry.EquivariantFlag.projPushPt_projSubspaceClass_mul`,
  `AlgebraicGeometry.EquivariantFlag.partialToGrassPushPull_projSubspaceClass`.
- **Graham positivity, homogeneity, and non-vanishing**:
  `AlgebraicGeometry.EquivariantFlag.grahamSubsemiring`,
  `AlgebraicGeometry.EquivariantFlag.IsGrahamPositive`,
  `AlgebraicGeometry.EquivariantFlag.isGrahamPositive_X_sub_X_of_lt`,
  `AlgebraicGeometry.EquivariantFlag.isGrahamPositive_pieriResiduePoly`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_isHomogeneous`,
  `AlgebraicGeometry.EquivariantFlag.pieriResiduePoly_ne_zero`,
  `AlgebraicGeometry.EquivariantFlag.not_isGrahamPositive_X_sub_X_of_gt`.
-/

@[expose] public section

namespace AlgebraicGeometry.EquivariantFlag

open TauCeti TauCeti.BraidGroup MvPolynomial

/-! ### Section 1: Pieri Residue Polynomials and Pascal Recurrence -/

section PieriResidue

variable {R : Type*} [CommRing R] {n : ℕ}

/-- For a strictly monotone map `c : Fin q ↪o Fin s`, `(c i).val + k ≤ (c ⟨i + k, _⟩).val`. -/
lemma orderEmb_add_le {q s : ℕ} (c : Fin q ↪o Fin s) (i : Fin q) :
    ∀ (k : ℕ) (hk : i.val + k < q), (c i).val + k ≤ (c ⟨i.val + k, hk⟩).val := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hp := ih (by omega)
    have hlt : (⟨i.val + k, by omega⟩ : Fin q) < ⟨i.val + (k + 1), hk⟩ := by
      simp [Fin.lt_def]
    have hs : (c ⟨i.val + k, by omega⟩).val < (c ⟨i.val + (k + 1), hk⟩).val := c.strictMono hlt
    omega

/-- Index bound `(c i).val - i.val < r` for `c : Fin q ↪o Fin s` with `s + 1 = q + r`. -/
lemma pieriIdx_lt {q r s : ℕ} (hcard : s + 1 = q + r) (c : Fin q ↪o Fin s) (i : Fin q) :
    (c i).val - i.val < r := by
  have hi := i.isLt
  have h1 : (c i).val + (q - 1 - i.val) ≤ (c ⟨q - 1, by omega⟩).val := by
    have h' := orderEmb_add_le c i (q - 1 - i.val) (by omega)
    have heq : (⟨i.val + (q - 1 - i.val), by omega⟩ : Fin q) = ⟨q - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at h'
  have h0 : 0 + (q - 1) ≤ (c ⟨q - 1, by omega⟩).val := by
    have h' := orderEmb_add_le c ⟨0, by omega⟩ (q - 1) (by dsimp; omega)
    have heq : (⟨(⟨0, by omega⟩ : Fin q).val + (q - 1), by dsimp; omega⟩ : Fin q) =
        ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at h'; omega
  have hlt := (c ⟨q - 1, by omega⟩).isLt
  omega

variable (R) in
/-- **Li–Ravikumar Pieri residue polynomial** $P_{a, b, q} \in R[t_0, \dots, t_{n-1}]$:
for sorted sets $a = \{a_0 < \dots < a_{r-1}\}$ and $b = \{b_0 < \dots < b_{s-1}\}$ with
$a$ nonempty and $s + 1 = q + r$,
$$P_{a, b, q} = \sum_{0 \le c_0 < \dots < c_{q-1} < s}
\prod_{i = 0}^{q - 1} (t_{b_{c_i}} - t_{a_{c_i - i}}),$$
and $0$ otherwise. -/
noncomputable def pieriResiduePoly (a b : Finset (Fin n)) (q : ℕ) : MvPolynomial (Fin n) R :=
  if h : a.Nonempty ∧ b.card + 1 = q + a.card then
    ∑ c : Fin q ↪o Fin b.card,
      ∏ i : Fin q,
        (X (b.orderEmbOfFin rfl (c i)) -
          X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, pieriIdx_lt h.2 c i⟩))
  else 0

lemma pieriResiduePoly_def (a b : Finset (Fin n)) (q : ℕ) :
    pieriResiduePoly R a b q =
      if h : a.Nonempty ∧ b.card + 1 = q + a.card then
        ∑ c : Fin q ↪o Fin b.card,
          ∏ i : Fin q,
            (X (b.orderEmbOfFin rfl (c i)) -
              X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, pieriIdx_lt h.2 c i⟩))
      else 0 := rfl

lemma pieriResiduePoly_empty (b : Finset (Fin n)) (q : ℕ) :
    pieriResiduePoly R ∅ b q = 0 := by
  rw [pieriResiduePoly_def]; simp

lemma pieriResiduePoly_eq_zero_of_card_ne {a b : Finset (Fin n)} {q : ℕ}
    (h : b.card + 1 ≠ q + a.card) : pieriResiduePoly R a b q = 0 := by
  rw [pieriResiduePoly_def, dite_eq_right (fun hc ↦ h hc.2)]

lemma pieriResiduePoly_zero {a b : Finset (Fin n)} (ha : a.Nonempty)
    (hcard : b.card + 1 = a.card) : pieriResiduePoly R a b 0 = 1 := by
  rw [pieriResiduePoly_def, dite_eq_left ⟨ha, by omega⟩]
  let e0 : Fin 0 ↪o Fin b.card := ⟨⟨Fin.elim0, fun x _ ↦ Fin.elim0 x⟩, fun {x _} ↦ Fin.elim0 x⟩
  have huniq : Finset.univ = ({e0} : Finset (Fin 0 ↪o Fin b.card)) := by
    ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext x; exact Fin.elim0 x
  rw [huniq, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]

lemma pieriResiduePoly_singleton (x : Fin n) (b : Finset (Fin n)) :
    pieriResiduePoly R {x} b b.card = ∏ y ∈ b, (X y - X x) := by
  rw [pieriResiduePoly_def, dite_eq_left ⟨Finset.singleton_nonempty x, by simp⟩]
  let eId : Fin b.card ↪o Fin b.card := RelEmbedding.refl (· ≤ ·)
  have huniq : Finset.univ = ({eId} : Finset (Fin b.card ↪o Fin b.card)) := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    have hle : ∀ k : ℕ, (hk : k < b.card) → k ≤ (c ⟨k, hk⟩).val := fun k ↦ by
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hp := ih (by omega)
        have hlt : (c ⟨k, by omega⟩).val < (c ⟨k + 1, hk⟩).val :=
          c.strictMono (by simp [Fin.lt_def])
        omega
    have hge : (c i).val ≤ i.val := by
      have h' := orderEmb_add_le c i (b.card - 1 - i.val) (by omega)
      have hlt := (c ⟨i.val + (b.card - 1 - i.val), by omega⟩).isLt
      omega
    exact le_antisymm hge (hle i.val i.isLt)
  rw [huniq, Finset.sum_singleton]
  refine Finset.prod_bij (fun i _ ↦ b.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.orderEmbOfFin_mem b rfl i
  · intro _ _ _ _ h; exact (b.orderEmbOfFin rfl).injective h
  · intro y hy
    have hrange : y ∈ Set.range (b.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := hrange
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro i _
    have hx_emb : ({x} : Finset (Fin n)).orderEmbOfFin rfl
        ⟨(eId i).val - i.val, by simp [eId]⟩ = x :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({x} : Finset (Fin n)) rfl _)
    change X (b.orderEmbOfFin rfl (eId i)) -
        X (({x} : Finset (Fin n)).orderEmbOfFin rfl ⟨(eId i).val - i.val, by simp [eId]⟩) =
      X (b.orderEmbOfFin rfl i) - X x
    rw [hx_emb]; rfl

private lemma orderEmbOfFin_last {s : Finset (Fin n)} (hs : s.Nonempty) :
    s.orderEmbOfFin rfl ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ = s.max' hs := by
  have hle := Finset.le_max' s _ (Finset.orderEmbOfFin_mem s rfl
    ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩)
  have hmem : s.max' hs ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.max'_mem s hs
  obtain ⟨k, hk⟩ := hmem
  exact le_antisymm hle (hk ▸ (s.orderEmbOfFin rfl).monotone (show k.val ≤ s.card - 1 by omega))

private lemma orderEmbOfFin_erase_max' {s : Finset (Fin n)} (hs : s.Nonempty)
    (i : Fin (s.erase (s.max' hs)).card) :
    (s.erase (s.max' hs)).orderEmbOfFin rfl i =
      s.orderEmbOfFin rfl ⟨i.val, by
        have hc := Finset.card_erase_of_mem (Finset.max'_mem s hs); omega⟩ := by
  have hc : (s.erase (s.max' hs)).card = s.card - 1 :=
    Finset.card_erase_of_mem (Finset.max'_mem s hs)
  let e : Fin (s.erase (s.max' hs)).card ↪o Fin n :=
    ⟨⟨fun j ↦ s.orderEmbOfFin rfl ⟨j.val, by omega⟩,
      fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val ((s.orderEmbOfFin rfl).injective h); simpa using this)⟩,
      fun {_ _} ↦ (s.orderEmbOfFin rfl).le_iff_le⟩
  have hrange : Set.range e = (s.erase (s.max' hs) : Set (Fin n)) := by
    ext y
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_erase, e]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨fun heq ↦ ?_, Finset.orderEmbOfFin_mem s rfl _⟩
      have hj := (s.orderEmbOfFin rfl).injective (heq.trans (orderEmbOfFin_last hs).symm)
      have := congrArg Fin.val hj
      dsimp at this; omega
    · rintro ⟨hne, hy⟩
      have hmem : y ∈ Set.range (s.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨k, rfl⟩ := hmem
      have hk_lt : k.val < (s.erase (s.max' hs)).card := by
        by_contra hge
        have hk_isLt := k.isLt
        have hk_eq : k = ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        exact hne (hk_eq ▸ orderEmbOfFin_last hs)
      exact ⟨⟨k.val, hk_lt⟩, rfl⟩
  have heq : (s.erase (s.max' hs)).orderEmbOfFin rfl = e :=
    (Finset.orderEmbOfFin_unique' rfl fun j ↦ by
      have : e j ∈ Set.range e := ⟨j, rfl⟩
      rwa [hrange] at this).symm
  rw [heq]; rfl

/-- **Pascal recurrence for `pieriResiduePoly`**: when `a` and `b` are nonempty, `1 ≤ q`, and
`b.card + 1 = q + a.card`, splitting the sum over `c : Fin q ↪o Fin b.card` according to whether
the last coordinate hits `b.card - 1` yields:
$$P_{a, b, q} = P_{a \setminus \{\max a\},\; b \setminus \{\max b\},\; q} +
(t_{\max b} - t_{\max a}) \cdot P_{a,\; b \setminus \{\max b\},\; q - 1}.$$ -/
theorem pieriResiduePoly_pascal {a b : Finset (Fin n)} {q : ℕ}
    (ha : a.Nonempty) (hb : b.Nonempty) (hq : 1 ≤ q) (hcard : b.card + 1 = q + a.card) :
    pieriResiduePoly R a b q =
      pieriResiduePoly R (a.erase (a.max' ha)) (b.erase (b.max' hb)) q +
      (X (b.max' hb) - X (a.max' ha)) *
        pieriResiduePoly R a (b.erase (b.max' hb)) (q - 1) := by
  classical
  have hcb : (b.erase (b.max' hb)).card = b.card - 1 :=
    Finset.card_erase_of_mem (Finset.max'_mem b hb)
  have hca : (a.erase (a.max' ha)).card = a.card - 1 :=
    Finset.card_erase_of_mem (Finset.max'_mem a ha)
  rw [pieriResiduePoly_def, dite_eq_left ⟨ha, hcard⟩]
  let lastQ : Fin q := ⟨q - 1, by omega⟩
  let S0 : Finset (Fin q ↪o Fin b.card) :=
    Finset.univ.filter fun c ↦ (c lastQ).val < b.card - 1
  let S1 : Finset (Fin q ↪o Fin b.card) :=
    Finset.univ.filter fun c ↦ (c lastQ).val = b.card - 1
  have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun c _ h0 h1 ↦ by omega
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext c; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt := (c lastQ).isLt
    have hpos := hb.card_pos
    exact ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · by_cases ha1 : a.card = 1
    · have hS0_empty : S0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hlt : (c lastQ).val < b.card - 1 := (Finset.mem_filter.mp hc).2
        have hle := orderEmb_add_le c ⟨0, by omega⟩ (q - 1) (by dsimp; omega)
        have heq : (⟨(⟨0, by omega⟩ : Fin q).val + (q - 1), by dsimp; omega⟩ : Fin q) = lastQ :=
          Fin.ext (by dsimp [lastQ]; omega)
        rw [heq] at hle; omega
      have hae : a.erase (a.max' ha) = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS0_empty, Finset.sum_empty, hae, pieriResiduePoly_empty]
    · have ha_ge2 : 2 ≤ a.card := by have := ha.card_pos; omega
      have ha' : (a.erase (a.max' ha)).Nonempty := Finset.card_pos.mp (by omega)
      rw [pieriResiduePoly_def, dite_eq_left ⟨ha', by omega⟩]
      refine Finset.sum_bij (fun c hc ↦
        ⟨⟨fun i ↦ ⟨(c i).val, by
            have hle : (c i).val ≤ (c lastQ).val := c.monotone (show i.val ≤ q - 1 by omega)
            have hlt : (c lastQ).val < b.card - 1 := (Finset.mem_filter.mp hc).2
            omega⟩,
          fun i j h ↦ c.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩,
          fun {i j} ↦ by exact c.le_iff_le⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ _ c₂ _ h
        ext i
        exact congrArg (fun f : Fin q ↪o Fin (b.erase (b.max' hb)).card ↦ (f i).val) h
      · intro c' _
        let c : Fin q ↪o Fin b.card :=
          ⟨⟨fun i ↦ ⟨(c' i).val, by have := (c' i).isLt; omega⟩,
            fun i j h ↦ c'.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩,
            fun {i j} ↦ by exact c'.le_iff_le⟩
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change (c' lastQ).val < b.card - 1
          have := (c' lastQ).isLt; omega
        · ext i; rfl
      · intro c hc
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hlt_c : (c lastQ).val < b.card - 1 := (Finset.mem_filter.mp hc).2
        have hle_i : (c i).val ≤ (c lastQ).val := c.monotone (show i.val ≤ q - 1 by omega)
        have hb_eq := orderEmbOfFin_erase_max' hb ⟨(c i).val, by omega⟩
        have hdiff_lt : (c i).val - i.val < (a.erase (a.max' ha)).card := by
          have hi := i.isLt
          have h' := orderEmb_add_le c i (q - 1 - i.val) (by omega)
          have heq : (⟨i.val + (q - 1 - i.val), by omega⟩ : Fin q) = lastQ :=
            Fin.ext (by dsimp [lastQ]; omega)
          rw [heq] at h'; omega
        have ha_eq := orderEmbOfFin_erase_max' ha ⟨(c i).val - i.val, hdiff_lt⟩
        change X (b.orderEmbOfFin rfl (c i)) -
            X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, pieriIdx_lt hcard c i⟩) =
          X ((b.erase (b.max' hb)).orderEmbOfFin rfl ⟨(c i).val, by omega⟩) -
            X ((a.erase (a.max' ha)).orderEmbOfFin rfl ⟨(c i).val - i.val, hdiff_lt⟩)
        rw [hb_eq, ha_eq]
  · have hcard' : (b.erase (b.max' hb)).card + 1 = q - 1 + a.card := by
      have := hb.card_pos; omega
    rw [pieriResiduePoly_def, dite_eq_left ⟨ha, hcard'⟩, Finset.mul_sum]
    refine Finset.sum_bij (fun c hc ↦
      ⟨⟨fun i ↦ ⟨(c ⟨i.val, by omega⟩).val, by
          have hlt : (c ⟨i.val, by omega⟩).val < (c lastQ).val :=
            c.strictMono (show (⟨i.val, by omega⟩ : Fin q) < lastQ by simp [Fin.lt_def, lastQ])
          have heq : (c lastQ).val = b.card - 1 := (Finset.mem_filter.mp hc).2
          omega⟩,
        fun i j h ↦ Fin.ext (by
          have := congrArg Fin.val (c.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          simpa using this)⟩,
        fun {i j} ↦ by
          change (c ⟨i.val, by omega⟩).val ≤ (c ⟨j.val, by omega⟩).val ↔ i.val ≤ j.val
          exact c.le_iff_le⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ h
      ext i
      by_cases hi : i.val < q - 1
      · exact congrArg (fun f : Fin (q - 1) ↪o Fin (b.erase (b.max' hb)).card ↦
          (f ⟨i.val, hi⟩).val) h
      · have hi_eq : i = lastQ := Fin.ext (by dsimp [lastQ]; omega)
        subst hi_eq
        exact (Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm
    · intro c' _
      let f : Fin q → Fin b.card := fun i ↦
        if hi : i.val < q - 1 then ⟨(c' ⟨i.val, hi⟩).val, by have := (c' ⟨i.val, hi⟩).isLt; omega⟩
        else ⟨b.card - 1, Nat.sub_lt hb.card_pos Nat.one_pos⟩
      have hf_mono : ∀ {i j : Fin q}, f i ≤ f j ↔ i ≤ j := fun {i j} ↦ by
        simp only [f, Fin.le_def]
        by_cases hi : i.val < q - 1 <;> by_cases hj : j.val < q - 1
        · rw [dite_eq_left hi, dite_eq_left hj]
          exact c'.le_iff_le
        · rw [dite_eq_left hi, dite_eq_right hj]
          have := (c' ⟨i.val, hi⟩).isLt; dsimp; omega
        · rw [dite_eq_right hi, dite_eq_left hj]
          have := (c' ⟨j.val, hj⟩).isLt; dsimp; omega
        · rw [dite_eq_right hi, dite_eq_right hj]
          dsimp; omega
      let c : Fin q ↪o Fin b.card :=
        ⟨⟨f, fun i j h ↦ le_antisymm (hf_mono.mp h.le) (hf_mono.mp h.symm.le)⟩, hf_mono⟩
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (f lastQ).val = b.card - 1
        have hnot : ¬ lastQ.val < q - 1 := by dsimp [lastQ]; omega
        simp [f, hnot]
      · ext i
        change (f ⟨i.val, by omega⟩).val = (c' i).val
        simp [f, i.isLt]
    · intro c hc
      have hlast_c : (c lastQ).val = b.card - 1 := (Finset.mem_filter.mp hc).2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastQ)]
      congr 1
      · have hb_last : b.orderEmbOfFin rfl (c lastQ) = b.max' hb := by
          have : c lastQ = ⟨b.card - 1, Nat.sub_lt hb.card_pos Nat.one_pos⟩ := Fin.ext hlast_c
          rw [this, orderEmbOfFin_last hb]
        have ha_last : a.orderEmbOfFin rfl
            ⟨(c lastQ).val - lastQ.val, pieriIdx_lt hcard c lastQ⟩ = a.max' ha := by
          have hval_lastQ : lastQ.val = q - 1 := rfl
          have : (⟨(c lastQ).val - lastQ.val, pieriIdx_lt hcard c lastQ⟩ : Fin a.card) =
              ⟨a.card - 1, Nat.sub_lt ha.card_pos Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          rw [this, orderEmbOfFin_last ha]
        rw [hb_last, ha_last]
      · refine Finset.prod_bij (fun i hi ↦ ⟨i.val, by
            have hne : i ≠ lastQ := Finset.ne_of_mem_erase hi
            have : i.val ≠ q - 1 := fun h ↦ hne (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _
          refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [lastQ] at this; omega,
              Finset.mem_univ _⟩, Fin.ext rfl⟩
        · intro i hi
          have hne : i ≠ lastQ := Finset.ne_of_mem_erase hi
          have hi_lt : i.val < q - 1 := by
            have : i.val ≠ q - 1 := fun h ↦ hne (Fin.ext h); omega
          have hlt_c : (c i).val < b.card - 1 := by
            have := c.strictMono (show i < lastQ by simp [Fin.lt_def, lastQ, hi_lt])
            omega
          have hb_eq := orderEmbOfFin_erase_max' hb ⟨(c i).val, by omega⟩
          change X (b.orderEmbOfFin rfl (c i)) -
              X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, pieriIdx_lt hcard c i⟩) =
            X ((b.erase (b.max' hb)).orderEmbOfFin rfl ⟨(c i).val, by omega⟩) -
              X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, _⟩)
          rw [hb_eq]

/-! ### Section 2: Lagrange Vanishing and the Li–Ravikumar Residue Formula -/

/-- **Lagrange vanishing identity**: for any subset `a : Finset (Fin n)` with `2 ≤ a.card`,
$\sum_{x \in a} \prod_{k \in a \setminus \{x\}} (t_k - t_x)^{-1} = 0$ in `EquivFrac R n`. -/
lemma sum_inv_prod_X_sub_X_eq_zero [IsDomain R] {a : Finset (Fin n)} (ha : 2 ≤ a.card) :
    ∑ x ∈ a, (algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
        (∏ k ∈ a.erase x, (X k - X x)))⁻¹ = 0 := by
  let v : Fin n → EquivFrac R n :=
    fun i ↦ algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (X i)
  have hv_inj : Function.Injective v := fun i j h ↦ by
    have hX := IsFractionRing.injective (MvPolynomial (Fin n) R) (EquivFrac R n) h
    by_contra hne
    exact X_sub_X_ne_zero (R := R) hne (sub_eq_zero.mpr hX.symm)
  have hsum := Lagrange.sum_basis (s := a) (v := v) hv_inj.injOn (Finset.card_pos.mp (by omega))
  have hcoeff := congrArg (Polynomial.lcoeff (EquivFrac R n) (a.card - 1)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_one,
    ite_eq_right (by omega : a.card - 1 ≠ 0)] at hcoeff
  have hterm : ∀ x ∈ a,
      (Lagrange.basis a v x).coeff (a.card - 1) =
        (-1 : EquivFrac R n) ^ (a.card - 1) *
          (algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
            (∏ k ∈ a.erase x, (X k - X x)))⁻¹ := fun x hx ↦ by
    rw [← Lagrange.natDegree_basis hv_inj.injOn hx, ← Polynomial.leadingCoeff,
      Lagrange.leadingCoeff_basis hv_inj.injOn hx, map_prod]
    have hprod_neg : (∏ k ∈ a.erase x, (v x - v k)) =
        (-1 : EquivFrac R n) ^ (a.card - 1) *
          ∏ k ∈ a.erase x, algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (X k - X x) := by
      have hcard_er : (a.erase x).card = a.card - 1 := Finset.card_erase_of_mem hx
      rw [← hcard_er, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [v, map_sub]; ring
    rw [hprod_neg, mul_inv, ← inv_pow, inv_neg, inv_one, Lagrange.natDegree_basis hv_inj.injOn hx]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hcoeff
  have hneg1 : (-1 : EquivFrac R n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero _ hneg1)

/-- Core rational localization sum identity behind the Li–Ravikumar theorem: for any
`a b : Finset (Fin n)`,
$$\sum_{x \in a} \frac{\prod_{y \in b} (t_y - t_x)}{\prod_{k \in a \setminus \{x\}} (t_k - t_x)}
= \begin{cases} P_{a, b, |b| + 1 - |a|} &
\text{if } a \ne \emptyset \text{ and } |a| \le |b| + 1, \\
0 & \text{otherwise.} \end{cases}$$ -/
theorem sum_prod_div_prod_eq_pieriResiduePoly [IsDomain R] (a b : Finset (Fin n)) :
    (∑ x ∈ a, algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (∏ y ∈ b, (X y - X x)) /
        algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (∏ k ∈ a.erase x, (X k - X x))) =
      algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
        (if a.Nonempty ∧ a.card ≤ b.card + 1 then
          pieriResiduePoly R a b (b.card + 1 - a.card)
        else 0) := by
  let ι : MvPolynomial (Fin n) R →+* EquivFrac R n :=
    algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
  change (∑ x ∈ a, ι (∏ y ∈ b, (X y - X x)) / ι (∏ k ∈ a.erase x, (X k - X x))) =
    ι (if a.Nonempty ∧ a.card ≤ b.card + 1 then
        pieriResiduePoly R a b (b.card + 1 - a.card) else 0)
  induction hb_card : b.card using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    subst hb_card
    by_cases ha : a.Nonempty
    · by_cases hbm : b.Nonempty
      · set b_max := b.max' hbm
        set a_max := a.max' ha
        set b' := b.erase b_max
        set a' := a.erase a_max
        have hb'_card : b'.card = b.card - 1 :=
          Finset.card_erase_of_mem (Finset.max'_mem b hbm)
        have hbm_pos : 1 ≤ b.card := hbm.card_pos
        have hlt_m : b'.card < b.card := by omega
        have hsplit : ∀ x ∈ a,
            ι (∏ y ∈ b, (X y - X x)) / ι (∏ k ∈ a.erase x, (X k - X x)) =
            (if x = a_max then 0
             else ι (∏ y ∈ b', (X y - X x)) / ι (∏ k ∈ a'.erase x, (X k - X x))) +
            ι (X b_max - X a_max) *
              (ι (∏ y ∈ b', (X y - X x)) / ι (∏ k ∈ a.erase x, (X k - X x))) := fun x hx ↦ by
          have hb_prod : (∏ y ∈ b, (X y - X x : MvPolynomial (Fin n) R)) =
              (X b_max - X x) * ∏ y ∈ b', (X y - X x) :=
            (Finset.mul_prod_erase b _ (Finset.max'_mem b hbm)).symm
          have hlin : (X b_max - X x : MvPolynomial (Fin n) R) =
              (X a_max - X x) + (X b_max - X a_max) := by ring
          rw [hb_prod, hlin, add_mul, map_add, add_div]
          congr 1
          · by_cases hxa : x = a_max
            · subst hxa; simp [sub_self]
            · rw [ite_eq_right hxa]
              have ha_mem : a_max ∈ a.erase x :=
                Finset.mem_erase.mpr ⟨Ne.symm hxa, Finset.max'_mem a ha⟩
              have ha_er : (a.erase x).erase a_max = a'.erase x := Finset.erase_right_comm
              have ha_prod : (∏ k ∈ a.erase x, (X k - X x : MvPolynomial (Fin n) R)) =
                  (X a_max - X x) * ∏ k ∈ a'.erase x, (X k - X x) := by
                rw [← ha_er]; exact (Finset.mul_prod_erase (a.erase x) _ ha_mem).symm
              have hnz : ι (X a_max - X x) ≠ 0 :=
                algebraMap_ne_zero (X_sub_X_ne_zero hxa)
              rw [ha_prod, map_mul, map_mul, mul_div_mul_left _ _ hnz]
          · rw [map_mul, mul_div_assoc]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hfirst : (∑ x ∈ a, if x = a_max then (0 : EquivFrac R n)
            else ι (∏ y ∈ b', (X y - X x)) / ι (∏ k ∈ a'.erase x, (X k - X x))) =
            ∑ x ∈ a', ι (∏ y ∈ b', (X y - X x)) / ι (∏ k ∈ a'.erase x, (X k - X x)) := by
          rw [← Finset.add_sum_erase a _ (Finset.max'_mem a ha), ite_eq_left rfl, zero_add]
          exact Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
        rw [hfirst, ih b'.card hlt_m a' b' rfl, ih b'.card hlt_m a b' rfl, ← map_mul, ← map_add]
        congr 1
        have hca' : a'.card = a.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem a ha)
        by_cases hle : a.card ≤ b.card + 1
        · rw [ite_eq_left (⟨ha, hle⟩ : a.Nonempty ∧ a.card ≤ b.card + 1)]
          by_cases hq0 : b.card + 1 = a.card
          · have ha'_ne : a'.Nonempty := Finset.card_pos.mp (by omega)
            have hle_a' : a'.card ≤ b'.card + 1 := by omega
            have hnot_a : ¬ a.card ≤ b'.card + 1 := by omega
            rw [ite_eq_left ⟨ha'_ne, hle_a'⟩, ite_eq_right (fun h ↦ hnot_a h.2),
              mul_zero, add_zero, show b.card + 1 - a.card = 0 by omega,
              show b'.card + 1 - a'.card = 0 by omega,
              pieriResiduePoly_zero ha hq0, pieriResiduePoly_zero ha'_ne (by omega)]
          · have hq1 : 1 ≤ b.card + 1 - a.card := by omega
            rw [pieriResiduePoly_pascal ha hbm hq1 (by omega)]
            have hle_a : a.card ≤ b'.card + 1 := by omega
            have h_rhs2 : (if a.Nonempty ∧ a.card ≤ b'.card + 1 then
                pieriResiduePoly R a b' (b'.card + 1 - a.card) else 0) =
                pieriResiduePoly R a b' (b.card + 1 - a.card - 1) := by
              rw [ite_eq_left ⟨ha, hle_a⟩,
                show b'.card + 1 - a.card = b.card + 1 - a.card - 1 by omega]
            rw [h_rhs2]
            by_cases ha'_ne : a'.Nonempty
            · have ha_pos := ha.card_pos
              rw [ite_eq_left (⟨ha'_ne, by omega⟩ : a'.Nonempty ∧ a'.card ≤ b'.card + 1),
                show b'.card + 1 - a'.card = b.card + 1 - a.card by omega]
            · have ha'_eq : a.erase (a.max' ha) = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha'_ne
              rw [ite_eq_right (fun h : a'.Nonempty ∧ a'.card ≤ b'.card + 1 ↦ ha'_ne h.1),
                ha'_eq, pieriResiduePoly_empty]
        · rw [ite_eq_right (fun h : a.Nonempty ∧ a.card ≤ b.card + 1 ↦ hle h.2),
            ite_eq_right (fun h : a'.Nonempty ∧ a'.card ≤ b'.card + 1 ↦ by omega),
            ite_eq_right (fun h : a.Nonempty ∧ a.card ≤ b'.card + 1 ↦ by omega),
            mul_zero, add_zero]
      · have hb0 : b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbm
        subst hb0
        simp only [Finset.prod_empty, map_one, one_div, Finset.card_empty, zero_add]
        by_cases ha1 : a.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ha1
          rw [ite_eq_left ⟨Finset.singleton_nonempty x, by simp⟩, Finset.sum_singleton,
            Finset.erase_singleton, Finset.prod_empty, map_one, inv_one,
            show 1 - ({x} : Finset (Fin n)).card = 0 by simp,
            pieriResiduePoly_zero (Finset.singleton_nonempty x) (by simp), map_one]
        · have ha2 : 2 ≤ a.card := by have := ha.card_pos; omega
          rw [ite_eq_right (fun h ↦ by omega), map_zero]
          exact sum_inv_prod_X_sub_X_eq_zero ha2
    · have ha0 : a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
      subst ha0; simp

/-- **Li–Ravikumar projective residue formula**: for arbitrary coordinate subspaces
$S, E \subseteq \{0, \dots, n - 1\}$,
$$\int_{\mathbb{P}^{n - 1}} [L_S]_T \cdot [L_E]_T =
P_{S \cap E,\; (S \cup E)^c,\; |(S \cup E)^c| + 1 - |S \cap E|}$$
whenever $S \cap E \ne \emptyset$ and $|S \cap E| \le |(S \cup E)^c| + 1$, and $0$ otherwise. -/
theorem projPushPt_projSubspaceClass_mul [IsDomain R] (S E : Finset (Fin n)) :
    projPushPt R (fun x ↦ algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
        (projSubspaceClass R S x * projSubspaceClass R E x)) =
      algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
        (if (S ∩ E).Nonempty ∧ (S ∩ E).card ≤ (S ∪ E)ᶜ.card + 1 then
          pieriResiduePoly R (S ∩ E) (S ∪ E)ᶜ ((S ∪ E)ᶜ.card + 1 - (S ∩ E).card)
        else 0) := by
  rw [projPushPt_def, ← sum_prod_div_prod_eq_pieriResiduePoly (R := R) (S ∩ E) (S ∪ E)ᶜ]
  rw [← Finset.sum_filter_of_ne (p := fun x ↦ x ∈ S ∩ E) (fun x _ hx ↦ by
    by_contra hnot
    have : projSubspaceClass R S x * projSubspaceClass R E x = 0 := by
      rw [Finset.mem_inter, not_and_or] at hnot
      rcases hnot with hS | hE
      · rw [projSubspaceClass_of_notMem hS, zero_mul]
      · rw [projSubspaceClass_of_notMem hE, mul_zero]
    exact hx (by rw [this, map_zero, zero_div]))]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
  have hxE : x ∈ E := (Finset.mem_inter.mp hx).2
  rw [projSubspaceClass_of_mem hxS, projSubspaceClass_of_mem hxE, projEulerClass_def]
  have hfactor : (∏ l ∈ Sᶜ, (X l - X x : MvPolynomial (Fin n) R)) * (∏ l ∈ Eᶜ, (X l - X x)) =
      (∏ l ∈ (S ∪ E)ᶜ, (X l - X x)) * (∏ l ∈ (S ∩ E)ᶜ, (X l - X x)) := by
    rw [← Finset.prod_union_inter, mul_comm]
    congr 1 <;> [rw [← Finset.compl_union]; rw [← Finset.compl_inter]]
  have heul : (∏ l ∈ Finset.univ.erase x, (X l - X x : MvPolynomial (Fin n) R)) =
      (∏ k ∈ (S ∩ E).erase x, (X k - X x)) * (∏ l ∈ (S ∩ E)ᶜ, (X l - X x)) := by
    have hdisj : Disjoint ((S ∩ E).erase x) (S ∩ E)ᶜ :=
      Finset.disjoint_left.mpr fun l hl h2 ↦ (Finset.mem_compl.mp h2) (Finset.mem_of_mem_erase hl)
    have hunion : (S ∩ E).erase x ∪ (S ∩ E)ᶜ = Finset.univ.erase x := by
      ext l; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ,
        and_true]
      constructor
      · rintro (⟨hne, _⟩ | hc)
        · exact hne
        · exact fun h ↦ hc (h ▸ hx)
      · intro hne
        by_cases hl : l ∈ S ∩ E
        · exact Or.inl ⟨hne, hl⟩
        · exact Or.inr hl
    rw [← hunion, Finset.prod_union hdisj]
  have hne : algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
      (∏ l ∈ (S ∩ E)ᶜ, (X l - X x)) ≠ 0 := by
    refine algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_)
    exact X_sub_X_ne_zero fun h ↦ (Finset.mem_compl.mp hl) (h ▸ hx)
  rw [hfactor, heul, map_mul, map_mul, mul_div_mul_right _ _ hne]

/-- **Evaluation of $\pi_* \psi^* [L_E]_T$ at a Grassmannian fixed point `I`**:
for any $I \in \binom{[n]}{m}$ and any subspace $E \subseteq [n]$,
$$(\pi_* \psi^* [L_E]_T)(I) = P_{I \cap E,\; (I \cup E)^c,\; |(I \cup E)^c| + 1 - |I \cap E|}$$
whenever $I \cap E \ne \emptyset$ and $|I \cap E| \le |(I \cup E)^c| + 1$ (and $0$ otherwise). -/
theorem partialToGrassPushPull_projSubspaceClass [IsDomain R] {m : ℕ}
    (I : {I : Finset (Fin n) // I.card = m}) (E : Finset (Fin n)) :
    partialToGrassPush R m (partialToProjPull R m
        (fun x ↦ algebraMap _ (EquivFrac R n) (projSubspaceClass R E x))) I =
      algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
        (if (I.1 ∩ E).Nonempty ∧ (I.1 ∩ E).card ≤ (I.1 ∪ E)ᶜ.card + 1 then
          pieriResiduePoly R (I.1 ∩ E) (I.1 ∪ E)ᶜ ((I.1 ∪ E)ᶜ.card + 1 - (I.1 ∩ E).card)
        else 0) := by
  rw [← projPushPt_projSubspaceClass_mul (R := R) I.1 E, projPushPt_def, partialToGrassPush_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ I.1
  · rw [dite_eq_left hx, partialToProjPull_def, projSubspaceClass_of_mem hx, projEulerClass_def]
    have hdisj : Disjoint (I.1.erase x) I.1ᶜ :=
      Finset.disjoint_left.mpr fun l hl h2 ↦ (Finset.mem_compl.mp h2) (Finset.mem_of_mem_erase hl)
    have hunion : I.1.erase x ∪ I.1ᶜ = Finset.univ.erase x := by
      ext l; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ,
        and_true]
      constructor
      · rintro (⟨hne, _⟩ | hc)
        · exact hne
        · exact fun h ↦ hc (h ▸ hx)
      · intro hne
        by_cases hl : l ∈ I.1
        · exact Or.inl ⟨hne, hl⟩
        · exact Or.inr hl
    have hne : algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
        (∏ l ∈ I.1ᶜ, (X l - X x)) ≠ 0 :=
      algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl ↦
        X_sub_X_ne_zero fun h ↦ (Finset.mem_compl.mp hl) (h ▸ hx))
    rw [← hunion, Finset.prod_union hdisj, map_mul, map_mul, mul_comm (algebraMap _ _ _),
      mul_div_mul_right _ _ hne]
  · rw [dite_eq_right hx, projSubspaceClass_of_notMem hx, zero_mul, map_zero, zero_div]

end PieriResidue

/-! ### Section 3: Graham Positivity, Homogeneity, Non-Vanishing, and Witnesses -/

section GrahamPositivity

variable {n : ℕ}

/-- The subsemiring $\mathbb{Z}_{\ge 0}[t_1 - t_0, \dots, t_{n-1} - t_{n-2}] \subseteq
\mathbb{Z}[t_0, \dots, t_{n-1}]$ generated by the simple positive roots `X (r+1) - X r`. -/
noncomputable def grahamSubsemiring (n : ℕ) : Subsemiring (MvPolynomial (Fin n) ℤ) :=
  Subsemiring.closure (Set.range fun r : Fin (n - 1) ↦ (X (strandSucc r) - X (strand r)))

/-- **Graham positivity**: a polynomial `f ∈ ℤ[t_0, ..., t_{n-1}]` is Graham-positive if it is a
polynomial with nonnegative integer coefficients in the simple root differences
`t_1 - t_0, ..., t_{n-1} - t_{n-2}`. -/
def IsGrahamPositive (f : MvPolynomial (Fin n) ℤ) : Prop :=
  f ∈ grahamSubsemiring n

lemma isGrahamPositive_iff (f : MvPolynomial (Fin n) ℤ) :
    IsGrahamPositive f ↔ f ∈ grahamSubsemiring n := Iff.rfl

@[simp]
lemma isGrahamPositive_zero : IsGrahamPositive (0 : MvPolynomial (Fin n) ℤ) :=
  (grahamSubsemiring n).zero_mem

@[simp]
lemma isGrahamPositive_one : IsGrahamPositive (1 : MvPolynomial (Fin n) ℤ) :=
  (grahamSubsemiring n).one_mem

lemma isGrahamPositive_add {f g : MvPolynomial (Fin n) ℤ}
    (hf : IsGrahamPositive f) (hg : IsGrahamPositive g) : IsGrahamPositive (f + g) :=
  (grahamSubsemiring n).add_mem hf hg

lemma isGrahamPositive_mul {f g : MvPolynomial (Fin n) ℤ}
    (hf : IsGrahamPositive f) (hg : IsGrahamPositive g) : IsGrahamPositive (f * g) :=
  (grahamSubsemiring n).mul_mem hf hg

lemma isGrahamPositive_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℤ)
    (hf : ∀ i ∈ s, IsGrahamPositive (f i)) : IsGrahamPositive (∑ i ∈ s, f i) :=
  sum_mem hf

lemma isGrahamPositive_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℤ)
    (hf : ∀ i ∈ s, IsGrahamPositive (f i)) : IsGrahamPositive (∏ i ∈ s, f i) :=
  prod_mem hf

/-- Every positive root `t_j - t_i` (`i < j`) is Graham-positive, being the telescoping sum
$\sum_{k = i}^{j - 1} (t_{k + 1} - t_k)$. -/
theorem isGrahamPositive_X_sub_X_of_lt {i j : Fin n} (hij : i < j) :
    IsGrahamPositive (X j - X i : MvPolynomial (Fin n) ℤ) := by
  suffices ∀ d : ℕ, ∀ (a b : Fin n), a.val + d = b.val → 1 ≤ d →
      IsGrahamPositive (X b - X a : MvPolynomial (Fin n) ℤ) from
    this (j.val - i.val) i j (by omega) (by omega)
  intro d
  induction d with
  | zero => intro _ _ _ h1; omega
  | succ d ih =>
    intro a b hab _
    by_cases hd0 : d = 0
    · subst hd0
      have hr : a.val < n - 1 := by omega
      have hgen : IsGrahamPositive (X (strandSucc ⟨a.val, hr⟩) - X (strand ⟨a.val, hr⟩) :
          MvPolynomial (Fin n) ℤ) := Subsemiring.subset_closure ⟨⟨a.val, hr⟩, rfl⟩
      have hb_eq : strandSucc ⟨a.val, hr⟩ = b := Fin.ext (by rw [val_strandSucc]; omega)
      have ha_eq : strand ⟨a.val, hr⟩ = a := Fin.ext (by rw [val_strand])
      rwa [hb_eq, ha_eq] at hgen
    · let c : Fin n := ⟨a.val + d, by omega⟩
      have h1 : IsGrahamPositive (X c - X a : MvPolynomial (Fin n) ℤ) := ih a c rfl (by omega)
      have hr : c.val < n - 1 := by dsimp [c]; omega
      have h2 : IsGrahamPositive (X b - X c : MvPolynomial (Fin n) ℤ) := by
        have hgen : IsGrahamPositive (X (strandSucc ⟨c.val, hr⟩) - X (strand ⟨c.val, hr⟩) :
            MvPolynomial (Fin n) ℤ) := Subsemiring.subset_closure ⟨⟨c.val, hr⟩, rfl⟩
        have hb_eq : strandSucc ⟨c.val, hr⟩ = b :=
          Fin.ext (by rw [val_strandSucc]; dsimp [c]; omega)
        have hc_eq : strand ⟨c.val, hr⟩ = c := Fin.ext (by rw [val_strand])
        rwa [hb_eq, hc_eq] at hgen
      have hsum : (X b - X a : MvPolynomial (Fin n) ℤ) = (X b - X c) + (X c - X a) := by ring
      rw [hsum]
      exact isGrahamPositive_add h2 h1

/-- **Graham positivity of `pieriResiduePoly`**: if every element of `a` is strictly less than
every element of `b`, then `pieriResiduePoly ℤ a b q` is Graham-positive. -/
theorem isGrahamPositive_pieriResiduePoly {a b : Finset (Fin n)} (q : ℕ)
    (hlt : ∀ x ∈ a, ∀ y ∈ b, x < y) :
    IsGrahamPositive (pieriResiduePoly ℤ a b q) := by
  rw [pieriResiduePoly_def]
  split_ifs with h
  · refine isGrahamPositive_sum _ _ fun c _ ↦ isGrahamPositive_prod _ _ fun i _ ↦ ?_
    exact isGrahamPositive_X_sub_X_of_lt
      (hlt _ (Finset.orderEmbOfFin_mem a rfl _) _ (Finset.orderEmbOfFin_mem b rfl _))
  · exact isGrahamPositive_zero

/-- **Homogeneity of `pieriResiduePoly`**: `pieriResiduePoly R a b q` is homogeneous of
degree `q` over any commutative ring `R`. -/
theorem pieriResiduePoly_isHomogeneous {R : Type*} [CommRing R] (a b : Finset (Fin n)) (q : ℕ) :
    (pieriResiduePoly R a b q).IsHomogeneous q := by
  rw [pieriResiduePoly_def]
  split_ifs with h
  · refine IsHomogeneous.sum _ _ _ fun c _ ↦ ?_
    have hq_sum : ∑ _i : Fin q, (1 : ℕ) = q := by simp
    simpa [hq_sum] using IsHomogeneous.prod Finset.univ
      (fun i : Fin q ↦ (X (b.orderEmbOfFin rfl (c i)) -
        X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, pieriIdx_lt h.2 c i⟩) : MvPolynomial (Fin n) R))
      (fun _ ↦ 1) (fun i _ ↦ (isHomogeneous_X R _).sub (isHomogeneous_X R _))
  · exact isHomogeneous_zero _ _ _

/-- **Non-vanishing of `pieriResiduePoly`**: if `a.Nonempty`, `b.card + 1 = q + a.card`, and
every element of `a` is strictly less than every element of `b`, then
`pieriResiduePoly ℤ a b q ≠ 0`. -/
theorem pieriResiduePoly_ne_zero {a b : Finset (Fin n)} {q : ℕ}
    (ha : a.Nonempty) (hcard : b.card + 1 = q + a.card) (hlt : ∀ x ∈ a, ∀ y ∈ b, x < y) :
    pieriResiduePoly ℤ a b q ≠ 0 := by
  intro h0
  have hev := congrArg (eval fun i : Fin n ↦ (i.val : ℤ)) h0
  rw [map_zero, pieriResiduePoly_def, dite_eq_left ⟨ha, hcard⟩, map_sum] at hev
  let term : (Fin q ↪o Fin b.card) → ℤ := fun c ↦
    eval (fun i : Fin n ↦ (i.val : ℤ))
      (∏ i : Fin q, (X (b.orderEmbOfFin rfl (c i)) -
        X (a.orderEmbOfFin rfl ⟨(c i).val - i.val, pieriIdx_lt hcard c i⟩)))
  have hpos : ∀ c : Fin q ↪o Fin b.card, 0 < term c := fun c ↦ by
    dsimp only [term]
    rw [map_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    simp only [map_sub, eval_X]
    have hlt_val := hlt _
      (Finset.orderEmbOfFin_mem a rfl ⟨(c i).val - i.val, pieriIdx_lt hcard c i⟩)
      _ (Finset.orderEmbOfFin_mem b rfl (c i))
    exact sub_pos.mpr (Int.ofNat_lt.mpr hlt_val)
  have hnonempty : (Finset.univ : Finset (Fin q ↪o Fin b.card)).Nonempty := by
    have hqb : q ≤ b.card := by have := ha.card_pos; omega
    exact ⟨⟨⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hqb⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩,
      fun {_ _} ↦ Iff.rfl⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ c : Fin q ↪o Fin b.card, term c :=
    Finset.sum_pos (fun c _ ↦ hpos c) hnonempty
  change (∑ c : Fin q ↪o Fin b.card, term c) = 0 at hev
  linarith

/-- Positive witness (`n = 2`): for `a = {0}`, `b = {1}`, `q = 1`, `pieriResiduePoly ℤ {0} {1} 1`
equals `X 1 - X 0`, is Graham-positive, and is nonzero. -/
example : pieriResiduePoly ℤ ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)} 1 =
    X (1 : Fin 2) - X (0 : Fin 2) ∧
    IsGrahamPositive (pieriResiduePoly ℤ ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)} 1) ∧
    pieriResiduePoly ℤ ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)} 1 ≠ 0 := by
  have hval : pieriResiduePoly ℤ ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)} 1 =
      X (1 : Fin 2) - X (0 : Fin 2) := by
    simpa using pieriResiduePoly_singleton (R := ℤ) (0 : Fin 2) {(1 : Fin 2)}
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; exact isGrahamPositive_X_sub_X_of_lt (by decide)
  · rw [hval]; exact X_sub_X_ne_zero (by decide)

/-- Negative witness: `X j - X i` with `j < i` is NOT Graham-positive (every Graham-positive
polynomial evaluates to `≥ 0` at `t_k = k`). -/
theorem not_isGrahamPositive_X_sub_X_of_gt {i j : Fin n} (hij : j < i) :
    ¬ IsGrahamPositive (X j - X i : MvPolynomial (Fin n) ℤ) := by
  intro hpos
  have heval_nonneg : ∀ f ∈ grahamSubsemiring n,
      0 ≤ eval (fun k : Fin n ↦ (k.val : ℤ)) f := by
    intro f hf
    induction hf using Subsemiring.closure_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      simp [val_strand, val_strandSucc]
    | zero => simp
    | one => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_nonneg ha hb
  have hge := heval_nonneg _ hpos
  simp only [map_sub, eval_X] at hge
  have hlt : (j.val : ℤ) < (i.val : ℤ) := Int.ofNat_lt.mpr hij
  linarith

/-- For any downward-closed initial segment `E = {x : Fin n | x.val < k}` and any
`I : Finset (Fin n)`, every element of `I ∩ E` is strictly less than every element of `(I ∪ E)ᶜ`,
so `pieriResiduePoly ℤ (I ∩ E) (I ∪ E)ᶜ q` is Graham-positive for every `q : ℕ`. -/
theorem isGrahamPositive_pieriResiduePoly_initSeg (I : Finset (Fin n)) (k q : ℕ) :
    let E : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val < k
    IsGrahamPositive (pieriResiduePoly ℤ (I ∩ E) (I ∪ E)ᶜ q) := by
  intro E
  refine isGrahamPositive_pieriResiduePoly q fun x hx y hy ↦ ?_
  have hxE : x.val < k := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hyE : ¬ y.val < k := by
    intro h
    exact (Finset.mem_compl.mp hy)
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact Fin.lt_def.mpr (by omega)

/-- Cardinality balance for an initial segment `E = {x : Fin n | x.val < k}` with `k ≤ n` and
`I.card + k ≤ n + 1`: `|(I ∪ E)ᶜ| + 1 - |I ∩ E| = n + 1 - I.card - k`. -/
theorem card_compl_union_initSeg_sub (I : Finset (Fin n)) {k : ℕ}
    (hk : k ≤ n) (hsum : I.card + k ≤ n + 1) :
    let E : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val < k
    (I ∩ E).card ≤ (I ∪ E)ᶜ.card + 1 ∧
      (I ∪ E)ᶜ.card + 1 - (I ∩ E).card = n + 1 - I.card - k := by
  intro E
  have hE : E.card = k := by
    have hbij : E = (Finset.univ : Finset (Fin k)).map
        ⟨fun i : Fin k ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext x
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcompl : (I ∪ E)ᶜ.card = n - (I ∪ E).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hiu := Finset.card_union_add_card_inter I E
  have hle_n : (I ∪ E).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ E)
  omega

/-- Concrete non-vacuity witness for `equivSchubertClass ℤ` on `Fl(2)`: at `w = Fin.revPerm`
(the transposition `(0 1)`), `[X_{w₀}]_T(w₀) = t_1 - t_0` is Graham-positive and nonzero, while
`[X_{w₀}]_T(1) = 0`. -/
example : equivSchubertClass ℤ (Fin.revPerm : Equiv.Perm (Fin 2)) Fin.revPerm =
    X (1 : Fin 2) - X (0 : Fin 2) ∧
    equivSchubertClass ℤ (Fin.revPerm : Equiv.Perm (Fin 2)) 1 = 0 ∧
    IsGrahamPositive (equivSchubertClass ℤ (Fin.revPerm : Equiv.Perm (Fin 2)) Fin.revPerm) := by
  have h1 : equivSchubertClass ℤ (Fin.revPerm : Equiv.Perm (Fin 2)) Fin.revPerm =
      X (1 : Fin 2) - X (0 : Fin 2) := by
    rw [equivSchubertClass_revPerm, ite_eq_left rfl]
    have hset : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
    rw [hset, Finset.prod_singleton]
  have h2 : equivSchubertClass ℤ (Fin.revPerm : Equiv.Perm (Fin 2)) 1 = 0 := by
    rw [equivSchubertClass_revPerm, ite_eq_right (by decide)]
  exact ⟨h1, h2, h1 ▸ isGrahamPositive_X_sub_X_of_lt (by decide)⟩

end GrahamPositivity

end AlgebraicGeometry.EquivariantFlag
