module

public import TauCeti.GroupTheory.Perm.Coxeter
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder

/-!
# Weak Bruhat Order on the Symmetric Group

This module specializes the weak Bruhat order on Coxeter groups to the symmetric group
`Equiv.Perm (Fin n)` equipped with the type-`A_{n-1}` Coxeter system
`TauCeti.permCoxeterSystem n`.

## Main definitions

* `Equiv.Perm.RightWeakLE` and `Equiv.Perm.LeftWeakLE`: the right and left weak Bruhat order
  relations on `Equiv.Perm (Fin n)` induced by `TauCeti.permCoxeterSystem n`.
* `Equiv.Perm.rightWeakPartialOrder` and `Equiv.Perm.leftWeakPartialOrder`: bundled `PartialOrder`
  instances on `Equiv.Perm (Fin n)` for the right and left weak orders.
* `Equiv.Perm.RightWeakCovBy` and `Equiv.Perm.LeftWeakCovBy`: covering relations in the right and
  left weak orders on `Equiv.Perm (Fin n)`.

## Main results

* `Equiv.Perm.card_inversions_eq_permCoxeterSystem_length`: the cardinality of
  `Finset.univ.inversions w` equals `(TauCeti.permCoxeterSystem n).length w`.
* `Equiv.Perm.inversions_mul_transposition_of_lt` and
  `Equiv.Perm.inversions_transposition_mul_of_lt`: exact updates of `Finset.univ.inversions` under
  right and left multiplication by an adjacent transposition `TauCeti.BraidGroup.transposition i`.
* `Equiv.Perm.leftWeakLE_iff_inversions_subset` and
  `Equiv.Perm.rightWeakLE_iff_inv_inversions_subset`: characterization of the left weak order by
  inclusion of inversion sets `Finset.univ.inversions u ⊆ Finset.univ.inversions w`, and of the
  right weak order by inclusion of inverse inversion sets
  `Finset.univ.inversions (u⁻¹ : Equiv.Perm (Fin n)) ⊆`
  `Finset.univ.inversions (w⁻¹ : Equiv.Perm (Fin n))`.
* `Equiv.Perm.rightWeakCovBy_iff_exists_transposition` and
  `Equiv.Perm.leftWeakCovBy_iff_exists_transposition`: adjacent-transposition characterizations of
  covering relations in the right and left weak orders.

All results are proved under standard Lean axioms.
-/

public section

namespace Equiv.Perm

/-! ### Weak order relations, partial orders, and cover relations -/

/-- The right weak Bruhat order relation on `Equiv.Perm (Fin n)`, induced by the type-`A_{n-1}`
Coxeter system `TauCeti.permCoxeterSystem n`. -/
@[expose]
def RightWeakLE {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  (TauCeti.permCoxeterSystem n).RightWeakLE u w

/-- Definitional unfolding of `Equiv.Perm.RightWeakLE`. -/
theorem rightWeakLE_def {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    RightWeakLE u w = (TauCeti.permCoxeterSystem n).RightWeakLE u w := (rfl)

/-- Characterization of `Equiv.Perm.RightWeakLE` in terms of `TauCeti.permCoxeterSystem`. -/
theorem rightWeakLE_iff {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    RightWeakLE u w ↔ (TauCeti.permCoxeterSystem n).RightWeakLE u w := Iff.rfl

/-- Reflexivity of `Equiv.Perm.RightWeakLE`. -/
@[refl]
theorem rightWeakLE_refl {n : ℕ} (w : Equiv.Perm (Fin n)) : RightWeakLE w w :=
  (TauCeti.permCoxeterSystem n).rightWeakLE_refl w

/-- Transitivity of `Equiv.Perm.RightWeakLE`. -/
theorem RightWeakLE.trans {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (h₁ : RightWeakLE u v) (h₂ : RightWeakLE v w) : RightWeakLE u w :=
  CoxeterSystem.RightWeakLE.trans h₁ h₂

/-- Antisymmetry of `Equiv.Perm.RightWeakLE`. -/
theorem RightWeakLE.antisymm {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h₁ : RightWeakLE u w) (h₂ : RightWeakLE w u) : u = w :=
  CoxeterSystem.RightWeakLE.antisymm h₁ h₂

/-- The identity permutation `1` is the bottom element for `Equiv.Perm.RightWeakLE`. -/
theorem one_rightWeakLE {n : ℕ} (w : Equiv.Perm (Fin n)) : RightWeakLE 1 w :=
  (TauCeti.permCoxeterSystem n).one_rightWeakLE w

/-- A permutation precedes `1` in the right weak order if and only if it equals `1`. -/
theorem rightWeakLE_one_iff {n : ℕ} {w : Equiv.Perm (Fin n)} : RightWeakLE w 1 ↔ w = 1 :=
  (TauCeti.permCoxeterSystem n).rightWeakLE_one_iff

/-- The left weak Bruhat order relation on `Equiv.Perm (Fin n)`, induced by the type-`A_{n-1}`
Coxeter system `TauCeti.permCoxeterSystem n`. -/
@[expose]
def LeftWeakLE {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  (TauCeti.permCoxeterSystem n).LeftWeakLE u w

/-- Definitional unfolding of `Equiv.Perm.LeftWeakLE`. -/
theorem leftWeakLE_def {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    LeftWeakLE u w = (TauCeti.permCoxeterSystem n).LeftWeakLE u w := (rfl)

/-- Characterization of `Equiv.Perm.LeftWeakLE` in terms of `TauCeti.permCoxeterSystem`. -/
theorem leftWeakLE_iff {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    LeftWeakLE u w ↔ (TauCeti.permCoxeterSystem n).LeftWeakLE u w := Iff.rfl

/-- Group inversion exchanges the left and right weak orders on `Equiv.Perm (Fin n)`. -/
theorem leftWeakLE_iff_rightWeakLE_inv {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    LeftWeakLE u w ↔ RightWeakLE u⁻¹ w⁻¹ :=
  (TauCeti.permCoxeterSystem n).leftWeakLE_iff_rightWeakLE_inv

/-- Group inversion exchanges the right and left weak orders on `Equiv.Perm (Fin n)`. -/
theorem rightWeakLE_iff_leftWeakLE_inv {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    RightWeakLE u w ↔ LeftWeakLE u⁻¹ w⁻¹ :=
  (TauCeti.permCoxeterSystem n).rightWeakLE_iff_leftWeakLE_inv

/-- Reflexivity of `Equiv.Perm.LeftWeakLE`. -/
@[refl]
theorem leftWeakLE_refl {n : ℕ} (w : Equiv.Perm (Fin n)) : LeftWeakLE w w :=
  (TauCeti.permCoxeterSystem n).leftWeakLE_refl w

/-- Transitivity of `Equiv.Perm.LeftWeakLE`. -/
theorem LeftWeakLE.trans {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (h₁ : LeftWeakLE u v) (h₂ : LeftWeakLE v w) : LeftWeakLE u w :=
  CoxeterSystem.LeftWeakLE.trans h₁ h₂

/-- Antisymmetry of `Equiv.Perm.LeftWeakLE`. -/
theorem LeftWeakLE.antisymm {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h₁ : LeftWeakLE u w) (h₂ : LeftWeakLE w u) : u = w :=
  CoxeterSystem.LeftWeakLE.antisymm h₁ h₂

/-- The identity permutation `1` is the bottom element for `Equiv.Perm.LeftWeakLE`. -/
theorem one_leftWeakLE {n : ℕ} (w : Equiv.Perm (Fin n)) : LeftWeakLE 1 w :=
  (TauCeti.permCoxeterSystem n).one_leftWeakLE w

/-- A permutation precedes `1` in the left weak order if and only if it equals `1`. -/
theorem leftWeakLE_one_iff {n : ℕ} {w : Equiv.Perm (Fin n)} : LeftWeakLE w 1 ↔ w = 1 :=
  (TauCeti.permCoxeterSystem n).leftWeakLE_one_iff

/-- The right weak order packaged as a `PartialOrder` on `Equiv.Perm (Fin n)`. -/
@[expose, instance_reducible]
def rightWeakPartialOrder (n : ℕ) : PartialOrder (Equiv.Perm (Fin n)) where
  le := RightWeakLE
  le_refl := rightWeakLE_refl
  le_trans _ _ _ := RightWeakLE.trans
  le_antisymm _ _ := RightWeakLE.antisymm

/-- The `≤` relation of `Equiv.Perm.rightWeakPartialOrder n` is `Equiv.Perm.RightWeakLE`. -/
@[simp]
theorem rightWeakPartialOrder_le (n : ℕ) :
    (rightWeakPartialOrder n).le = RightWeakLE := (rfl)

/-- The strict `<` relation of `Equiv.Perm.rightWeakPartialOrder n` is `RightWeakLE u w ∧ u ≠ w`. -/
@[simp]
theorem rightWeakPartialOrder_lt {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    (rightWeakPartialOrder n).lt u w ↔ RightWeakLE u w ∧ u ≠ w :=
  @lt_iff_le_and_ne (Equiv.Perm (Fin n)) (rightWeakPartialOrder n) u w

/-- The left weak order packaged as a `PartialOrder` on `Equiv.Perm (Fin n)`. -/
@[expose, instance_reducible]
def leftWeakPartialOrder (n : ℕ) : PartialOrder (Equiv.Perm (Fin n)) where
  le := LeftWeakLE
  le_refl := leftWeakLE_refl
  le_trans _ _ _ := LeftWeakLE.trans
  le_antisymm _ _ := LeftWeakLE.antisymm

/-- The `≤` relation of `Equiv.Perm.leftWeakPartialOrder n` is `Equiv.Perm.LeftWeakLE`. -/
@[simp]
theorem leftWeakPartialOrder_le (n : ℕ) :
    (leftWeakPartialOrder n).le = LeftWeakLE := (rfl)

/-- The strict `<` relation of `Equiv.Perm.leftWeakPartialOrder n` is `LeftWeakLE u w ∧ u ≠ w`. -/
@[simp]
theorem leftWeakPartialOrder_lt {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    (leftWeakPartialOrder n).lt u w ↔ LeftWeakLE u w ∧ u ≠ w :=
  @lt_iff_le_and_ne (Equiv.Perm (Fin n)) (leftWeakPartialOrder n) u w

/-- The covering relation in the right weak order on `Equiv.Perm (Fin n)`. -/
@[expose]
def RightWeakCovBy {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  @CovBy (Equiv.Perm (Fin n)) (rightWeakPartialOrder n).toLT u w

/-- Definitional unfolding of `Equiv.Perm.RightWeakCovBy`. -/
theorem rightWeakCovBy_def {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    RightWeakCovBy u w = @CovBy (Equiv.Perm (Fin n)) (rightWeakPartialOrder n).toLT u w := (rfl)

/-- The covering relation in the left weak order on `Equiv.Perm (Fin n)`. -/
@[expose]
def LeftWeakCovBy {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  @CovBy (Equiv.Perm (Fin n)) (leftWeakPartialOrder n).toLT u w

/-- Definitional unfolding of `Equiv.Perm.LeftWeakCovBy`. -/
theorem leftWeakCovBy_def {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    LeftWeakCovBy u w = @CovBy (Equiv.Perm (Fin n)) (leftWeakPartialOrder n).toLT u w := (rfl)

/-! ### Inversions, Coxeter length, and adjacent transpositions -/

/-- The number of inversions of `w : Equiv.Perm (Fin n)` equals its Coxeter length in
`TauCeti.permCoxeterSystem n`. -/
theorem card_inversions_eq_permCoxeterSystem_length {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Finset.univ.inversions w).card = (TauCeti.permCoxeterSystem n).length w := by
  rw [Finset.inversions_univ, TauCeti.permCoxeterSystem_length_eq_card_inversion]

/-- Right multiplication by `TauCeti.BraidGroup.transposition i` conjugates the inversion set of `w`
by the adjacent transposition and adjoins `(strand i, strandSucc i)` when
`w (strand i) < w (strandSucc i)`. -/
theorem inversions_mul_transposition_of_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : w (TauCeti.BraidGroup.strand i) < w (TauCeti.BraidGroup.strandSucc i)) :
    Finset.univ.inversions (w * TauCeti.BraidGroup.transposition i) =
      insert (TauCeti.BraidGroup.strand i, TauCeti.BraidGroup.strandSucc i)
        ((Finset.univ.inversions w).map
          (Equiv.prodCongr (TauCeti.BraidGroup.transposition i)
            (TauCeti.BraidGroup.transposition i)).toEmbedding) := by
  set τ := TauCeti.BraidGroup.transposition i
  set e : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr τ τ
  have hτ : τ.symm = τ := by
    simp [τ, TauCeti.BraidGroup.transposition_eq_swap]
  ext ⟨x, y⟩
  rw [Finset.mem_insert, Finset.mem_map_equiv, Finset.inversions_univ, Finset.inversions_univ,
    Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq, e, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, hτ, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨hxy, hw⟩
    rcases (τ.injective.ne hxy.ne).lt_or_gt with hτxy | hyx
    · exact Or.inr ⟨hτxy, hw⟩
    · exact Or.inl (TauCeti.BraidGroup.eq_strand_of_transposition_lt hxy hyx)
  · rintro (⟨rfl, rfl⟩ | ⟨hτxy, hw⟩)
    · refine ⟨Fin.lt_def.mpr (by simp), ?_⟩
      simpa [τ] using h
    · refine ⟨?_, hw⟩
      by_contra hxy
      have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) fun hyx ↦ by
        simp [hyx] at hτxy
      obtain ⟨rfl, rfl⟩ := TauCeti.BraidGroup.eq_strand_of_transposition_lt hyx hτxy
      simp only [τ, TauCeti.BraidGroup.transposition_apply_strand,
        TauCeti.BraidGroup.transposition_apply_strandSucc] at hw
      exact lt_asymm hw h

/-- Left multiplication by `TauCeti.BraidGroup.transposition i` inserts
`(w⁻¹ (strand i), w⁻¹ (strandSucc i))` into `Finset.univ.inversions w` whenever
`w⁻¹ (strand i) < w⁻¹ (strandSucc i)`. -/
theorem inversions_transposition_mul_of_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : w⁻¹ (TauCeti.BraidGroup.strand i) < w⁻¹ (TauCeti.BraidGroup.strandSucc i)) :
    Finset.univ.inversions (TauCeti.BraidGroup.transposition i * w) =
      insert (w⁻¹ (TauCeti.BraidGroup.strand i), w⁻¹ (TauCeti.BraidGroup.strandSucc i))
        (Finset.univ.inversions w) := by
  set τ := TauCeti.BraidGroup.transposition i
  set a := w⁻¹ (TauCeti.BraidGroup.strand i)
  set b := w⁻¹ (TauCeti.BraidGroup.strandSucc i)
  have hwa : w a = TauCeti.BraidGroup.strand i := w.apply_symm_apply _
  have hwb : w b = TauCeti.BraidGroup.strandSucc i := w.apply_symm_apply _
  ext ⟨x, y⟩
  simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Prod.mk.injEq, Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hp : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := hp
    simp only [and_self, true_or, iff_true]
    refine ⟨h, ?_⟩
    rw [hwa, hwb]
    simp only [τ, TauCeti.BraidGroup.transposition_apply_strand,
      TauCeti.BraidGroup.transposition_apply_strandSucc, Fin.lt_def,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    omega
  · simp only [hp, false_or]
    refine and_congr_right fun hxy ↦ ?_
    have hwxy : w x ≠ w y := w.injective.ne hxy.ne
    have hnot1 : ¬ (w x = TauCeti.BraidGroup.strand i ∧ w y = TauCeti.BraidGroup.strandSucc i) := by
      rintro ⟨hx, hy⟩
      exact hp ⟨w.injective (hx.trans hwa.symm), w.injective (hy.trans hwb.symm)⟩
    have hnot2 : ¬ (w x = TauCeti.BraidGroup.strandSucc i ∧ w y = TauCeti.BraidGroup.strand i) := by
      rintro ⟨hx, hy⟩
      have hxb : x = b := w.injective (hx.trans hwb.symm)
      have hya : y = a := w.injective (hy.trans hwa.symm)
      exact lt_asymm h (hya ▸ hxb ▸ hxy)
    have hwx : (w x : ℕ) ≠ (w y : ℕ) := fun he ↦ hwxy (Fin.ext he)
    have hn1 : ¬ ((w x : ℕ) = (i : ℕ) ∧ (w y : ℕ) = (i : ℕ) + 1) := by
      rintro ⟨hx, hy⟩
      exact hnot1 ⟨Fin.ext (hx.trans (TauCeti.BraidGroup.val_strand i).symm),
        Fin.ext (hy.trans (TauCeti.BraidGroup.val_strandSucc i).symm)⟩
    have hn2 : ¬ ((w x : ℕ) = (i : ℕ) + 1 ∧ (w y : ℕ) = (i : ℕ)) := by
      rintro ⟨hx, hy⟩
      exact hnot2 ⟨Fin.ext (hx.trans (TauCeti.BraidGroup.val_strandSucc i).symm),
        Fin.ext (hy.trans (TauCeti.BraidGroup.val_strand i).symm)⟩
    simp only [τ, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega

/-- Passing to inverses, right multiplication by `TauCeti.BraidGroup.transposition i` inserts
`(w (strand i), w (strandSucc i))` into `Finset.univ.inversions w⁻¹` whenever
`w (strand i) < w (strandSucc i)`. -/
theorem inversions_inv_mul_transposition_of_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : w (TauCeti.BraidGroup.strand i) < w (TauCeti.BraidGroup.strandSucc i)) :
    Finset.univ.inversions ((w * TauCeti.BraidGroup.transposition i)⁻¹ : Equiv.Perm (Fin n)) =
      insert (w (TauCeti.BraidGroup.strand i), w (TauCeti.BraidGroup.strandSucc i))
        (Finset.univ.inversions (w⁻¹ : Equiv.Perm (Fin n))) := by
  have hτ : (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i := by
    rw [inv_eq_iff_mul_eq_one, TauCeti.BraidGroup.transposition_mul_self]
  rw [mul_inv_rev, hτ]
  simpa using inversions_transposition_mul_of_lt (w := w⁻¹) (by simpa using h)

/-! ### Inversion-set characterization of weak orders -/

private lemma not_inversions_eq_of_inv_lt {n : ℕ} {p q : Equiv.Perm (Fin n)} {v : Fin n}
    (hpq : p⁻¹ v < q⁻¹ v) (hmin : ∀ v' < v, p⁻¹ v' = q⁻¹ v')
    (hinv : Finset.univ.inversions p = Finset.univ.inversions q) : False := by
  set a := p⁻¹ v
  set b := q⁻¹ v
  have hpa : p a = v := p.apply_symm_apply v
  have hqb : q b = v := q.apply_symm_apply v
  have hpb_ne : p b ≠ v := fun h ↦ hpq.ne (p.injective (hpa.trans h.symm))
  have hpb_not_lt : ¬ p b < v := by
    intro hlt
    have h1 := congrArg q (hmin (p b) hlt)
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
    exact hpb_ne (h1.symm.trans hqb)
  have hqa_ne : q a ≠ v := fun h ↦ hpq.ne (q.injective (h.trans hqb.symm))
  have hqa_not_lt : ¬ q a < v := by
    intro hlt
    have h1 := congrArg p (hmin (q a) hlt)
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
    exact hqa_ne (h1.trans hpa)
  have hpab : p a < p b := hpa ▸ lt_of_le_of_ne (not_lt.mp hpb_not_lt) hpb_ne.symm
  have hqba : q b < q a := hqb ▸ lt_of_le_of_ne (not_lt.mp hqa_not_lt) hqa_ne.symm
  have hmemq : (a, b) ∈ Finset.univ.inversions q := by
    simp [Finset.inversions_univ, hpq, hqba]
  rw [← hinv, Finset.inversions_univ, Finset.mem_filter] at hmemq
  exact lt_asymm hpab hmemq.2.2

private lemma eq_of_inversions_eq {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h : Finset.univ.inversions u = Finset.univ.inversions w) : u = w := by
  classical
  by_contra hne
  have hinv_ne : u⁻¹ ≠ w⁻¹ := fun he ↦ hne (inv_injective he)
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ u⁻¹ v ≠ w⁻¹ v
  have hS : S.Nonempty := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hinv_ne
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let v := S.min' hS
  have hv_mem : u⁻¹ v ≠ w⁻¹ v := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hmin : ∀ v' < v, u⁻¹ v' = w⁻¹ v' := by
    intro v' hv'
    by_contra hne'
    have hm : v' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v', hne'⟩
    exact not_lt_of_ge (S.min'_le v' hm) hv'
  rcases lt_or_gt_of_ne hv_mem with hlt | hgt
  · exact not_inversions_eq_of_inv_lt hlt hmin h
  · exact not_inversions_eq_of_inv_lt hgt (fun v' hv' ↦ (hmin v' hv').symm) h.symm

private lemma exists_adj_value_of_inversions_sdiff {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hsub : Finset.univ.inversions u ⊆ Finset.univ.inversions w)
    (hne : (Finset.univ.inversions w \ Finset.univ.inversions u).Nonempty) :
    ∃ i : Fin (n - 1),
      u⁻¹ (TauCeti.BraidGroup.strand i) < u⁻¹ (TauCeti.BraidGroup.strandSucc i) ∧
      (u⁻¹ (TauCeti.BraidGroup.strand i), u⁻¹ (TauCeti.BraidGroup.strandSucc i)) ∈
        Finset.univ.inversions w := by
  let D := Finset.univ.inversions w \ Finset.univ.inversions u
  obtain ⟨p₀, hp₀D, hp₀min⟩ :=
    Finset.exists_min_image D (fun p : Fin n × Fin n ↦ (u p.2 : ℕ) - (u p.1 : ℕ)) hne
  rcases p₀ with ⟨a, b⟩
  obtain ⟨hp₀w, hp₀u⟩ := Finset.mem_sdiff.mp hp₀D
  rw [Finset.inversions_univ, Finset.mem_filter] at hp₀w hp₀u
  obtain ⟨-, hab, hwba⟩ := hp₀w
  have huab : u a < u b :=
    lt_of_le_of_ne (not_lt.mp fun huba ↦ hp₀u ⟨Finset.mem_univ _, hab, huba⟩)
      (u.injective.ne hab.ne)
  have hspan : (u b : ℕ) = (u a : ℕ) + 1 := by
    by_contra hnot
    let v : Fin n := ⟨(u a : ℕ) + 1, by omega⟩
    let c := u⁻¹ v
    have huc : u c = v := u.apply_symm_apply v
    have huac : u a < u c := Fin.lt_def.mpr (by simp [huc, v])
    have hucb : u c < u b := Fin.lt_def.mpr (by simp [huc, v]; omega)
    have hca_ne : c ≠ a := fun h ↦ huac.ne' (congrArg u h)
    have hcb_ne : c ≠ b := fun h ↦ hucb.ne (congrArg u h)
    rcases lt_or_gt_of_ne hca_ne with hca | hac
    · have hcau : (c, a) ∈ Finset.univ.inversions u := by
        simp [Finset.inversions_univ, hca, huac]
      have hcaw : (c, a) ∈ Finset.univ.inversions w := hsub hcau
      rw [Finset.inversions_univ, Finset.mem_filter] at hcaw
      have hcbD : (c, b) ∈ D := by
        rw [Finset.mem_sdiff, Finset.inversions_univ, Finset.inversions_univ,
          Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hca.trans hab, hwba.trans hcaw.2.2⟩, ?_⟩
        rintro ⟨-, -, hubc⟩
        exact lt_asymm hucb hubc
      have hle := hp₀min (c, b) hcbD
      simp only [huc, v] at hle
      omega
    · rcases lt_or_gt_of_ne hcb_ne with hcb | hbc
      · have hnot_acu : (a, c) ∉ Finset.univ.inversions u := by
          rw [Finset.inversions_univ, Finset.mem_filter]
          rintro ⟨-, -, huca⟩
          exact lt_asymm huac huca
        have hnot_cbu : (c, b) ∉ Finset.univ.inversions u := by
          rw [Finset.inversions_univ, Finset.mem_filter]
          rintro ⟨-, -, hubc⟩
          exact lt_asymm hucb hubc
        rcases lt_or_gt_of_ne (w.injective.ne hac.ne') with hwca | hwac
        · have hacD : (a, c) ∈ D := by
            rw [Finset.mem_sdiff, Finset.inversions_univ, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, hac, hwca⟩, hnot_acu⟩
          have hle := hp₀min (a, c) hacD
          simp only [huc, v] at hle
          omega
        · have hcbD : (c, b) ∈ D := by
            rw [Finset.mem_sdiff, Finset.inversions_univ, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, hcb, hwba.trans hwac⟩, hnot_cbu⟩
          have hle := hp₀min (c, b) hcbD
          simp only [huc, v] at hle
          omega
      · have hbcu : (b, c) ∈ Finset.univ.inversions u := by
          simp [Finset.inversions_univ, hbc, hucb]
        have hbcw : (b, c) ∈ Finset.univ.inversions w := hsub hbcu
        rw [Finset.inversions_univ, Finset.mem_filter] at hbcw
        have hacD : (a, c) ∈ D := by
          rw [Finset.mem_sdiff, Finset.inversions_univ, Finset.inversions_univ,
            Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, hab.trans hbc, hbcw.2.2.trans hwba⟩, ?_⟩
          rintro ⟨-, -, huca⟩
          exact lt_asymm huac huca
        have hle := hp₀min (a, c) hacD
        simp only [huc, v] at hle
        omega
  let i : Fin (n - 1) := ⟨(u a : ℕ), by omega⟩
  have hsi : u a = TauCeti.BraidGroup.strand i :=
    Fin.ext (TauCeti.BraidGroup.val_strand i).symm
  have hssi : u b = TauCeti.BraidGroup.strandSucc i :=
    Fin.ext (hspan.trans (TauCeti.BraidGroup.val_strandSucc i).symm)
  have hia : u⁻¹ (TauCeti.BraidGroup.strand i) = a := by rw [← hsi]; simp
  have hib : u⁻¹ (TauCeti.BraidGroup.strandSucc i) = b := by rw [← hssi]; simp
  refine ⟨i, ?_, ?_⟩
  · rw [hia, hib]; exact hab
  · rw [hia, hib, Finset.inversions_univ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hab, hwba⟩

/-- **Inversion-set characterization of the left weak order.** For permutations `u, w` of `Fin n`,
`u` precedes `w` in the left weak Bruhat order if and only if every inversion of `u` is an
inversion of `w`. -/
theorem leftWeakLE_iff_inversions_subset {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    LeftWeakLE u w ↔ Finset.univ.inversions u ⊆ Finset.univ.inversions w := by
  let cs := TauCeti.permCoxeterSystem n
  refine ⟨fun h ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨ω₁, ω₂, hred, hu, hw⟩ :=
      cs.rightWeakLE_iff_exists_isReduced_append.mp (leftWeakLE_iff_rightWeakLE_inv.mp h)
    have hinv_prod : ∀ L : List (Fin (n - 1)), (cs.wordProd L)⁻¹ = cs.wordProd L.reverse := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [cs.wordProd_cons, mul_inv_rev, ih, List.reverse_cons, cs.wordProd_append,
          cs.wordProd_singleton, cs.inv_simple]
    have hwinv : w = cs.wordProd (ω₂.reverse ++ ω₁.reverse) := by
      have h2 := congrArg Inv.inv hw
      rw [inv_inv, hinv_prod, List.reverse_append] at h2
      exact h2.symm
    have huinv : u = cs.wordProd ω₁.reverse := by
      have h2 := congrArg Inv.inv hu
      rw [inv_inv, hinv_prod] at h2
      exact h2.symm
    have hred_rev : cs.IsReduced (ω₂.reverse ++ ω₁.reverse) := by
      rw [← List.reverse_append]
      exact hred.reverse
    rw [hwinv, huinv]
    clear h hw hu hwinv huinv hred u w
    generalize hrev : ω₂.reverse = η at hred_rev
    clear hrev ω₂
    induction η with
    | nil => simp
    | cons i ω ih =>
      rw [List.cons_append, cs.wordProd_cons, TauCeti.permCoxeterSystem_simple]
      have hred_tail : cs.IsReduced (ω ++ ω₁.reverse) := by
        have hd1 := hred_rev.drop 1
        simpa using hd1
      have hnot_desc : ¬ cs.IsLeftDescent (cs.wordProd (ω ++ ω₁.reverse)) i := by
        intro hd
        have hlen := cs.isLeftDescent_iff.mp hd
        have heq1 := hred_rev.eq
        have heq2 := hred_tail.eq
        rw [List.cons_append, cs.wordProd_cons, List.length_cons] at heq1
        omega
      have hlt : (cs.wordProd (ω ++ ω₁.reverse))⁻¹ (TauCeti.BraidGroup.strand i) <
          (cs.wordProd (ω ++ ω₁.reverse))⁻¹ (TauCeti.BraidGroup.strandSucc i) := by
        have hne := (cs.wordProd (ω ++ ω₁.reverse))⁻¹.injective.ne
          (TauCeti.BraidGroup.strand_ne_strandSucc i)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · exact absurd (TauCeti.isLeftDescent_permCoxeterSystem_iff.mpr hgt) hnot_desc
      rw [inversions_transposition_mul_of_lt hlt]
      exact Finset.Subset.trans (ih hred_tail) (Finset.subset_insert _ _)
  · induction hd : (Finset.univ.inversions w \ Finset.univ.inversions u).card generalizing u with
    | zero =>
      have hemp : Finset.univ.inversions w \ Finset.univ.inversions u = ∅ :=
        Finset.card_eq_zero.mp hd
      have heq : Finset.univ.inversions u = Finset.univ.inversions w :=
        Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [eq_of_inversions_eq heq]
    | succ d ih =>
      have hne : (Finset.univ.inversions w \ Finset.univ.inversions u).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hlt, hmemw⟩ := exists_adj_value_of_inversions_sdiff hsub hne
      let s := TauCeti.BraidGroup.transposition i
      let v := s * u
      have hvinv : Finset.univ.inversions v =
          insert (u⁻¹ (TauCeti.BraidGroup.strand i), u⁻¹ (TauCeti.BraidGroup.strandSucc i))
            (Finset.univ.inversions u) :=
        inversions_transposition_mul_of_lt hlt
      have hnotu : (u⁻¹ (TauCeti.BraidGroup.strand i), u⁻¹ (TauCeti.BraidGroup.strandSucc i)) ∉
          Finset.univ.inversions u := by
        rw [Finset.inversions_univ, Finset.mem_filter]
        rintro ⟨-, -, hbad⟩
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Fin.lt_def,
          TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc] at hbad
        omega
      have hvsub : Finset.univ.inversions v ⊆ Finset.univ.inversions w := by
        rw [hvinv]
        exact Finset.insert_subset hmemw hsub
      have hvcard : (Finset.univ.inversions w \ Finset.univ.inversions v).card = d := by
        have hdiff : Finset.univ.inversions w \ Finset.univ.inversions v =
            (Finset.univ.inversions w \ Finset.univ.inversions u).erase
              (u⁻¹ (TauCeti.BraidGroup.strand i), u⁻¹ (TauCeti.BraidGroup.strandSucc i)) := by
          rw [hvinv, Finset.sdiff_insert]
        rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hmemw, hnotu⟩), hd]
        omega
      have huv : LeftWeakLE u v := by
        rw [leftWeakLE_iff, CoxeterSystem.leftWeakLE_iff,
          ← card_inversions_eq_permCoxeterSystem_length u,
          ← card_inversions_eq_permCoxeterSystem_length v, hvinv,
          Finset.card_insert_of_notMem hnotu]
        have hvu : v * u⁻¹ = s := by simp [v, mul_assoc]
        rw [hvu]
        have hlen_s : cs.length s = 1 := by
          dsimp [s]
          rw [← TauCeti.permCoxeterSystem_simple i, cs.length_simple]
        rw [hlen_s]
        omega
      exact huv.trans (ih hvsub hvcard)

/-- **Inversion-set characterization of the right weak order.** For permutations `u, w` of `Fin n`,
`u` precedes `w` in the right weak Bruhat order if and only if the inversion set of `u⁻¹` is
contained in the inversion set of `w⁻¹`. -/
theorem rightWeakLE_iff_inv_inversions_subset {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    RightWeakLE u w ↔
      Finset.univ.inversions (u⁻¹ : Equiv.Perm (Fin n)) ⊆
        Finset.univ.inversions (w⁻¹ : Equiv.Perm (Fin n)) :=
  rightWeakLE_iff_leftWeakLE_inv.trans leftWeakLE_iff_inversions_subset

/-! ### Covering relations in the right and left weak orders -/

private lemma rightWeakCovBy_iff_covBy_rightWeak {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    RightWeakCovBy u w ↔
      CovBy (CoxeterSystem.RightWeak.ofElem (cs := TauCeti.permCoxeterSystem n) u)
        (CoxeterSystem.RightWeak.ofElem (cs := TauCeti.permCoxeterSystem n) w) := by
  dsimp only [RightWeakCovBy, CovBy]
  rw [rightWeakPartialOrder_lt, CoxeterSystem.RightWeak.lt_iff,
    CoxeterSystem.RightWeak.elem_ofElem, CoxeterSystem.RightWeak.elem_ofElem]
  refine and_congr Iff.rfl ⟨fun h c hac hcb ↦ ?_, fun h c hac hcb ↦ ?_⟩
  · rw [CoxeterSystem.RightWeak.lt_iff, CoxeterSystem.RightWeak.elem_ofElem] at hac hcb
    exact h (c := c.elem) (rightWeakPartialOrder_lt.mpr hac) (rightWeakPartialOrder_lt.mpr hcb)
  · rw [rightWeakPartialOrder_lt] at hac hcb
    exact h (CoxeterSystem.RightWeak.lt_iff.mpr hac) (CoxeterSystem.RightWeak.lt_iff.mpr hcb)

/-- **Cover characterization of the right weak order on `Equiv.Perm (Fin n)`.** `w` covers `u` in
the right weak Bruhat order if and only if `w = u * TauCeti.BraidGroup.transposition i` for some
adjacent transposition `i` with `u (strand i) < u (strandSucc i)`. -/
theorem rightWeakCovBy_iff_exists_transposition {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    RightWeakCovBy u w ↔
      ∃ i : Fin (n - 1),
        u (TauCeti.BraidGroup.strand i) < u (TauCeti.BraidGroup.strandSucc i) ∧
        w = u * TauCeti.BraidGroup.transposition i := by
  rw [rightWeakCovBy_iff_covBy_rightWeak, (TauCeti.permCoxeterSystem n).covBy_rightWeak_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl, hlen⟩
    rw [TauCeti.permCoxeterSystem_simple] at hlen ⊢
    refine ⟨i, ?_, rfl⟩
    have hne := u.injective.ne (TauCeti.BraidGroup.strand_ne_strandSucc i)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · have hd := TauCeti.isRightDescent_permCoxeterSystem_iff.mpr hgt
      rw [CoxeterSystem.IsRightDescent, TauCeti.permCoxeterSystem_simple] at hd
      omega
  · rintro ⟨i, hlt, rfl⟩
    refine ⟨i, by rw [TauCeti.permCoxeterSystem_simple], ?_⟩
    rw [← TauCeti.permCoxeterSystem_simple i,
      ← card_inversions_eq_permCoxeterSystem_length u,
      ← card_inversions_eq_permCoxeterSystem_length (u * (TauCeti.permCoxeterSystem n).simple i),
      TauCeti.permCoxeterSystem_simple, inversions_mul_transposition_of_lt hlt,
      Finset.card_insert_of_notMem, Finset.card_map]
    rw [Finset.mem_map_equiv, Finset.inversions_univ, Finset.mem_filter]
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
      TauCeti.BraidGroup.transposition_eq_swap, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rintro ⟨-, hbad, -⟩
    exact lt_asymm hbad (Fin.lt_def.mpr (by simp))

private lemma leftWeakCovBy_iff_rightWeakCovBy_inv {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    LeftWeakCovBy u w ↔ RightWeakCovBy u⁻¹ w⁻¹ := by
  dsimp only [LeftWeakCovBy, RightWeakCovBy, CovBy]
  rw [leftWeakPartialOrder_lt, rightWeakPartialOrder_lt,
    leftWeakLE_iff_rightWeakLE_inv, inv_inj.ne]
  refine and_congr Iff.rfl ⟨fun h c hac hcb ↦ ?_, fun h c hac hcb ↦ ?_⟩
  · rw [rightWeakPartialOrder_lt] at hac hcb
    refine h (c := c⁻¹) ?_ ?_
    · rw [leftWeakPartialOrder_lt, leftWeakLE_iff_rightWeakLE_inv, inv_inv]
      exact ⟨hac.1, fun he ↦ hac.2 (inv_injective (by simpa using he))⟩
    · rw [leftWeakPartialOrder_lt, leftWeakLE_iff_rightWeakLE_inv, inv_inv]
      exact ⟨hcb.1, fun he ↦ hcb.2 (inv_injective (by simpa using he))⟩
  · rw [leftWeakPartialOrder_lt, leftWeakLE_iff_rightWeakLE_inv] at hac hcb
    refine h (c := c⁻¹) ?_ ?_
    · rw [rightWeakPartialOrder_lt]
      exact ⟨hac.1, inv_inj.ne.mpr hac.2⟩
    · rw [rightWeakPartialOrder_lt]
      exact ⟨hcb.1, inv_inj.ne.mpr hcb.2⟩

/-- **Cover characterization of the left weak order on `Equiv.Perm (Fin n)`.** `w` covers `u` in
the left weak Bruhat order if and only if `w = TauCeti.BraidGroup.transposition i * u` for some
adjacent transposition `i` with `u⁻¹ (strand i) < u⁻¹ (strandSucc i)`. -/
theorem leftWeakCovBy_iff_exists_transposition {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    LeftWeakCovBy u w ↔
      ∃ i : Fin (n - 1),
        u⁻¹ (TauCeti.BraidGroup.strand i) < u⁻¹ (TauCeti.BraidGroup.strandSucc i) ∧
        w = TauCeti.BraidGroup.transposition i * u := by
  rw [leftWeakCovBy_iff_rightWeakCovBy_inv, rightWeakCovBy_iff_exists_transposition]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hτ : (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i := by
    rw [inv_eq_iff_mul_eq_one, TauCeti.BraidGroup.transposition_mul_self]
  constructor
  · intro h
    have h1 := congrArg Inv.inv h
    rw [inv_inv, mul_inv_rev, inv_inv, hτ] at h1
    exact h1
  · rintro rfl
    rw [mul_inv_rev, hτ]

/-! ### Non-vacuity witnesses on `Equiv.Perm (Fin 3)` -/

/-- Non-vacuity witness on `Equiv.Perm (Fin 3)`: `s₁ * s₀` covers `s₁` in the right weak order
with `Finset.univ.inversions s₁⁻¹ ⊆ Finset.univ.inversions (s₁ * s₀)⁻¹`, whereas
`Finset.univ.inversions s₁` is not contained in `Finset.univ.inversions (s₁ * s₀)`. -/
theorem exists_rightWeakCovBy_and_inv_inversions_subset_permFinThree :
    ∃ u w : Equiv.Perm (Fin 3),
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      RightWeakCovBy u w ∧
      RightWeakLE u w ∧
      u ≠ w ∧
      Finset.univ.inversions (u⁻¹ : Equiv.Perm (Fin 3)) ⊆
        Finset.univ.inversions (w⁻¹ : Equiv.Perm (Fin 3)) ∧
      ¬ (Finset.univ.inversions u ⊆ Finset.univ.inversions w) := by
  let s0 : Equiv.Perm (Fin 3) := TauCeti.BraidGroup.transposition (n := 3) 0
  let s1 : Equiv.Perm (Fin 3) := TauCeti.BraidGroup.transposition (n := 3) 1
  let w : Equiv.Perm (Fin 3) := s1 * s0
  have hlt : s1 (TauCeti.BraidGroup.strand (0 : Fin 2)) <
      s1 (TauCeti.BraidGroup.strandSucc (0 : Fin 2)) := by
    simp only [s1, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    decide
  have hcov : RightWeakCovBy s1 w :=
    rightWeakCovBy_iff_exists_transposition.mpr ⟨0, hlt, rfl⟩
  obtain ⟨hle, hne⟩ := rightWeakPartialOrder_lt.mp hcov.1
  have hsub_inv : Finset.univ.inversions (s1⁻¹ : Equiv.Perm (Fin 3)) ⊆
      Finset.univ.inversions (w⁻¹ : Equiv.Perm (Fin 3)) :=
    rightWeakLE_iff_inv_inversions_subset.mp hle
  have hnot_sub : ¬ (Finset.univ.inversions s1 ⊆ Finset.univ.inversions w) := by
    intro hsub
    have hmem : ((1 : Fin 3), (2 : Fin 3)) ∈ Finset.univ.inversions s1 := by
      simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
        s1, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply]
      decide
    have hmemw := hsub hmem
    simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
      w, s1, s0, Equiv.Perm.coe_mul, Function.comp_apply, Fin.lt_def,
      TauCeti.BraidGroup.val_transposition_apply] at hmemw
    revert hmemw
    decide
  exact ⟨s1, w, inferInstance, hcov, hle, hne, hsub_inv, hnot_sub⟩

/-- Non-vacuity witness on `Equiv.Perm (Fin 3)`: `s₀ * s₁` covers `s₁` in the left weak order
and satisfies `Finset.univ.inversions s₁ ⊆ Finset.univ.inversions (s₀ * s₁)`. -/
theorem exists_leftWeakCovBy_and_inversions_subset_permFinThree :
    ∃ u w : Equiv.Perm (Fin 3),
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      LeftWeakCovBy u w ∧
      LeftWeakLE u w ∧
      u ≠ w ∧
      Finset.univ.inversions u ⊆ Finset.univ.inversions w := by
  let s0 : Equiv.Perm (Fin 3) := TauCeti.BraidGroup.transposition (n := 3) 0
  let s1 : Equiv.Perm (Fin 3) := TauCeti.BraidGroup.transposition (n := 3) 1
  let w : Equiv.Perm (Fin 3) := s0 * s1
  have hs1_inv : s1⁻¹ = s1 := by
    dsimp [s1]
    rw [inv_eq_iff_mul_eq_one, TauCeti.BraidGroup.transposition_mul_self]
  have hlt : s1⁻¹ (TauCeti.BraidGroup.strand (0 : Fin 2)) <
      s1⁻¹ (TauCeti.BraidGroup.strandSucc (0 : Fin 2)) := by
    rw [hs1_inv]
    simp only [s1, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    decide
  have hcov : LeftWeakCovBy s1 w :=
    leftWeakCovBy_iff_exists_transposition.mpr ⟨0, hlt, rfl⟩
  obtain ⟨hle, hne⟩ := leftWeakPartialOrder_lt.mp hcov.1
  exact ⟨s1, w, inferInstance, hcov, hle, hne, leftWeakLE_iff_inversions_subset.mp hle⟩

end Equiv.Perm
