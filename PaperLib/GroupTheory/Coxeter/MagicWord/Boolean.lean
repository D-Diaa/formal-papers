module

public import PaperLib.GroupTheory.Coxeter.MagicWord.Basic

import PaperLib.GroupTheory.Coxeter.ParabolicLattice

/-!
# Boolean Bruhat Intervals from Magic Words, Disjoint Concatenation, and Witnesses

Building on `PaperLib.GroupTheory.Coxeter.MagicWord.Basic`, this module proves directly within
Coxeter group theory—without Schubert geometry or crystallographic assumptions—that every Bruhat
interval `[v, w]` admitting a magic word `Q` is a Boolean poset of rank
`cs.length w - cs.length v`, establishes disjoint-support concatenation of magic words, and
provides concrete non-vacuity and separation witnesses in `S₃` and `S₄`:

1. **Boolean Bruhat intervals**: `CoxeterSystem.IsBooleanBruhatInterval` with
   `isBooleanBruhatInterval_iff`, uniqueness of subexpressions for every `u ∈ [v, w]`
   (`IsMagicWord.existsUnique_subexprProd_of_mem_Icc`), the upper-subcube order isomorphism
   `IsMagicWord.subexprOrderIso`, the Boolean hypercube order isomorphism
   `IsMagicWord.orderIsoBool`, and `IsMagicWord.isBooleanBruhatInterval`.
2. **Disjoint-support concatenation**: `IsMagicWord.append_of_disjoint_commute`, concatenating
   magic words supported on disjoint commuting simple-reflection sets.
3. **Concrete non-vacuity and separation witnesses**: sharpness of the non-descent magic-word
   criterion in `S₃` (`not_isMagicWord_append_singleton_witness_perm3`), a dimension-`4` Boolean
   magic-word witness in `S₄` (`isMagicWord_witness_perm4`), and an almost-magic but non-magic
   witness in `S₄` (`isAlmostMagicWord_not_isMagicWord_witness_perm4`).

## Main declarations

* `CoxeterSystem.IsBooleanBruhatInterval`, `CoxeterSystem.isBooleanBruhatInterval_iff`: definition
  and unfolding characterization of Boolean Bruhat intervals.
* `CoxeterSystem.IsMagicWord.existsUnique_subexprProd_of_mem_Icc`,
  `CoxeterSystem.IsMagicWord.subexprOrderIso`, `CoxeterSystem.IsMagicWord.orderIsoBool`,
  `CoxeterSystem.IsMagicWord.isBooleanBruhatInterval`: pure Coxeter-theoretic proof that every
  Bruhat interval admitting a magic word is a Boolean poset of rank `cs.length w - cs.length v`.
* `CoxeterSystem.IsMagicWord.append_of_disjoint_commute`: concatenation of magic words on disjoint
  commuting index sets.
* `CoxeterSystem.not_isMagicWord_append_singleton_witness_perm3`,
  `CoxeterSystem.isMagicWord_witness_perm4`,
  `CoxeterSystem.isAlmostMagicWord_not_isMagicWord_witness_perm4`: concrete non-vacuity and
  separation witnesses on `TauCeti.permCoxeterSystem 3` and `TauCeti.permCoxeterSystem 4`.
-/

public section

namespace CoxeterSystem

/-! ### 1. Pure Coxeter-Theoretic Proof that Magic Words Yield Boolean Bruhat Intervals -/

section BooleanInterval

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A Bruhat interval `[v, w]` in `cs` is a **Boolean Bruhat interval** (or hypercube) if the
closed interval `Set.Icc v w` under `cs.bruhatPartialOrder` is order-isomorphic to the Boolean
hypercube `Fin (cs.length w - cs.length v) → Bool`. -/
def IsBooleanBruhatInterval (v w : W) : Prop :=
  let _ : PartialOrder W := cs.bruhatPartialOrder
  Nonempty (Set.Icc v w ≃o (Fin (cs.length w - cs.length v) → Bool))

/-- Definitional unfolding of `IsBooleanBruhatInterval`. -/
@[grind =]
theorem isBooleanBruhatInterval_iff (v w : W) :
    cs.IsBooleanBruhatInterval v w ↔
      let _ : PartialOrder W := cs.bruhatPartialOrder
      Nonempty (Set.Icc v w ≃o (Fin (cs.length w - cs.length v) → Bool)) :=
  Iff.rfl

private lemma eq_mul_simple_aux {a b : W} {s : B} (h : a * cs.simple s = b) :
    a = b * cs.simple s := by
  rw [← h, mul_assoc, cs.simple_mul_simple_self, mul_one]

private lemma isRightDescent_mul_simple_iff_aux {w : W} {s : B} :
    cs.IsRightDescent (w * cs.simple s) s ↔ ¬ cs.IsRightDescent w s := by
  rw [cs.isRightDescent_iff_not_isRightDescent_mul, mul_assoc, cs.simple_mul_simple_self, mul_one]

private lemma wordProd_prefix_of_append_singleton_aux {Q : List B} {w : W} {s : B}
    (hw : cs.wordProd (Q ++ [s]) = w) : cs.wordProd Q = w * cs.simple s :=
  cs.eq_mul_simple_aux (by simpa [cs.wordProd_append, cs.wordProd_singleton] using hw)

private lemma bruhatPartialOrder_le_iff_aux {x y : W} :
    @LE.le W cs.bruhatPartialOrder.toLE x y ↔ cs.BruhatLE x y := by
  rw [show (@LE.le W cs.bruhatPartialOrder.toLE x y) = cs.bruhatPartialOrder.le x y from rfl,
    cs.bruhatPartialOrder_le]

private lemma mem_Icc_bruhat_iff_aux {a b x : W} :
    (let _ : PartialOrder W := cs.bruhatPartialOrder; x ∈ Set.Icc a b) ↔
      cs.BruhatLE a x ∧ cs.BruhatLE x b := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  simp only [Set.mem_Icc, cs.bruhatPartialOrder_le_iff_aux]

private lemma bool_eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b with
  | false => exact absurd h (by decide)
  | true => rfl

private lemma length_subexprWord_cons (a : B) (Q : List B) (σ : Fin (a :: Q).length → Bool) :
    (subexprWord (a :: Q) σ).length =
      (if σ 0 then 1 else 0) + (subexprWord Q (σ ∘ Fin.succ)).length := by
  rw [subexprWord_cons]; cases σ 0 <;> simp [add_comm]

private lemma length_subexprWord_eq_card_true (Q : List B) (σ : Fin Q.length → Bool) :
    (subexprWord Q σ).length = (Finset.univ.filter (fun i : Fin Q.length ↦ σ i = true)).card := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    rw [length_subexprWord_cons, ih (σ ∘ Fin.succ)]
    simp only [Finset.card_filter]
    exact (Fin.sum_univ_succ (f := fun i : Fin (Q.length + 1) ↦ if σ i = true then 1 else 0)).symm

private lemma card_false_eq_length_sub {Q : List B} {v w : W}
    (h : cs.IsMagicWord v w Q) {σ₀ : Fin Q.length → Bool} (hσ₀ : cs.subexprProd Q σ₀ = v) :
    (Finset.univ.filter (fun i : Fin Q.length ↦ σ₀ i = false)).card =
      cs.length w - cs.length v := by
  have hlenQ : Q.length = cs.length w := by rw [← h.wordProd_eq, h.isReduced.eq]
  have hlenv : (subexprWord Q σ₀).length = cs.length v := by
    rw [← hσ₀, subexprProd_def, (h.unique_subexpr_isReduced hσ₀).eq]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin Q.length))) (p := fun i ↦ σ₀ i = true)
  have hneg : Finset.univ.filter (fun i : Fin Q.length ↦ ¬ σ₀ i = true) =
      Finset.univ.filter (fun i : Fin Q.length ↦ σ₀ i = false) := by ext i; simp
  rw [hneg, Finset.card_univ, Fintype.card_fin, ← length_subexprWord_eq_card_true Q σ₀,
    hlenv] at hpart
  omega

private def MagicSubexprProp (Q : List B) (v w : W) (σ₀ : Fin Q.length → Bool) : Prop :=
  (∀ u, cs.BruhatLE v u → cs.BruhatLE u w →
    ∃! σ : Fin Q.length → Bool, cs.subexprProd Q σ = u) ∧
  (∀ u, cs.BruhatLE v u → cs.BruhatLE u w →
    ∀ σ : Fin Q.length → Bool, cs.subexprProd Q σ = u → σ₀ ≤ σ) ∧
  (∀ σ : Fin Q.length → Bool, σ₀ ≤ σ →
    cs.BruhatLE v (cs.subexprProd Q σ) ∧ cs.BruhatLE (cs.subexprProd Q σ) w) ∧
  (∀ σ₁ σ₂ : Fin Q.length → Bool, σ₀ ≤ σ₁ → σ₀ ≤ σ₂ →
    (σ₁ ≤ σ₂ ↔ cs.BruhatLE (cs.subexprProd Q σ₁) (cs.subexprProd Q σ₂)))

private lemma magic_step_not_isRightDescent {Q : List B} {s : B} {v w : W}
    (h : cs.IsMagicWord v w (Q ++ [s])) {σ₀ : Fin (Q ++ [s]).length → Bool}
    (hvn : ¬ cs.IsRightDescent v s) (hlast₀ : subexprLast σ₀ = false)
    (ih : cs.MagicSubexprProp Q v (w * cs.simple s) (subexprInit σ₀)) :
    cs.MagicSubexprProp (Q ++ [s]) v w σ₀ := by
  have hws := ((cs.isReduced_append_singleton_iff_of_wordProd h.wordProd_eq).mp h.isReduced).2
  have hQred := (cs.isReduced_append_singleton_iff.mp h.isReduced).1
  have hQprod := cs.wordProd_prefix_of_append_singleton_aux h.wordProd_eq
  obtain ⟨-, hvsws_not⟩ := h.prefix_of_not_isRightDescent cs hvn
  obtain ⟨ih_uniq, ih_ge, ih_mem, ih_ord⟩ := ih
  have hnot_mul : ∀ u, cs.BruhatLE v u → ¬ cs.IsRightDescent u s →
      ¬ cs.BruhatLE (u * cs.simple s) (w * cs.simple s) := fun u hvu hun huws ↦
    hvsws_not ((hvu.mul_simple_of_not_isRightDescent s hun).trans huws)
  have hnot_le : ∀ u, cs.BruhatLE v u → cs.IsRightDescent u s →
      ¬ cs.BruhatLE u (w * cs.simple s) := fun u hvu hus huws ↦
    hvsws_not ((hvu.mul_simple_of_isRightDescent s hus).trans huws)
  have hτ_nd : ∀ τ : Fin Q.length → Bool, subexprInit σ₀ ≤ τ →
      ¬ cs.IsRightDescent (cs.subexprProd Q τ) s := fun τ hτ hd ↦
    hnot_le _ (ih_mem τ hτ).1 hd (ih_mem τ hτ).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hvu huw
    by_cases hus : cs.IsRightDescent u s
    · have hus_ws := (huw.mul_simple_of_isRightDescent s hws).bruhatLE_mul_simple
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hus)
      obtain ⟨τ, hτprod, hτuniq⟩ := ih_uniq (u * cs.simple s) (hvu.bruhatLE_mul_simple hvn) hus_ws
      refine ⟨subexprSnoc (s := s) τ true, ?_, fun ρ hρprod ↦ ?_⟩
      · change cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) τ true) = u
        rw [cs.subexprProd_append_singleton_true, hτprod, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      · change cs.subexprProd (Q ++ [s]) ρ = u at hρprod
        have hl := cs.subexprLast_eq_true_of_not_bruhatLE hQred hQprod (cs.bruhatLE_refl u)
          (hnot_le u hvu hus) hρprod
        have hi := hτuniq (subexprInit ρ)
          (cs.eq_mul_simple_aux ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hρprod))
        rw [← subexprSnoc_subexprInit_subexprLast ρ, hl, hi]
    · obtain ⟨τ, hτprod, hτuniq⟩ := ih_uniq u hvu (huw.bruhatLE_mul_simple hus)
      refine ⟨subexprSnoc (s := s) τ false, ?_, fun ρ hρprod ↦ ?_⟩
      · change cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) τ false) = u
        rw [cs.subexprProd_append_singleton_false, hτprod]
      · change cs.subexprProd (Q ++ [s]) ρ = u at hρprod
        cases hl : subexprLast ρ with
        | false =>
          have hi := hτuniq (subexprInit ρ)
            ((cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hρprod)
          rw [← subexprSnoc_subexprInit_subexprLast ρ, hl, hi]
        | true =>
          have hinit :=
            cs.eq_mul_simple_aux ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hρprod)
          exact absurd (hinit ▸ hQprod ▸ cs.bruhatLE_subexprProd_wordProd_of_isReduced hQred _)
            (hnot_mul u hvu hus)
  · intro u hvu _ σ hσp
    rw [subexpr_le_iff_init_and_last, hlast₀]
    refine ⟨?_, Bool.false_le _⟩
    cases hl : subexprLast σ with
    | false =>
      have hi := (cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hσp
      exact ih_ge u hvu (hi ▸ hQprod ▸ cs.bruhatLE_subexprProd_wordProd_of_isReduced hQred _) _ hi
    | true =>
      have hi := cs.eq_mul_simple_aux ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hσp)
      exact ih_ge (u * cs.simple s) (hvu.bruhatLE_mul_simple hvn)
        (hi ▸ hQprod ▸ cs.bruhatLE_subexprProd_wordProd_of_isReduced hQred _) _ hi
  · intro σ hσge
    have hi := (subexpr_le_iff_init_and_last.mp hσge).1
    refine ⟨?_, h.wordProd_eq ▸ cs.bruhatLE_subexprProd_wordProd_of_isReduced h.isReduced σ⟩
    cases hl : subexprLast σ with
    | false => rw [cs.subexprProd_of_subexprLast_eq_false hl]; exact (ih_mem _ hi).1
    | true =>
      rw [cs.subexprProd_of_subexprLast_eq_true hl]
      exact (ih_mem _ hi).1.trans (cs.bruhatStep_mul_simple s
        (cs.not_isRightDescent_iff.mp (hτ_nd _ hi) ▸ Nat.lt_succ_self _)).bruhatLE
  · intro σ₁ σ₂ h₁ h₂
    have hi₁ := (subexpr_le_iff_init_and_last.mp h₁).1
    have hi₂ := (subexpr_le_iff_init_and_last.mp h₂).1
    have hnd₁ := hτ_nd _ hi₁
    have hnd₂ := hτ_nd _ hi₂
    have hord := ih_ord (subexprInit σ₁) (subexprInit σ₂) hi₁ hi₂
    rw [subexpr_le_iff_init_and_last]
    cases hl₁ : subexprLast σ₁ <;> cases hl₂ : subexprLast σ₂
    · rw [cs.subexprProd_of_subexprLast_eq_false hl₁, cs.subexprProd_of_subexprLast_eq_false hl₂]
      simpa using hord
    · rw [cs.subexprProd_of_subexprLast_eq_false hl₁, cs.subexprProd_of_subexprLast_eq_true hl₂]
      simp only [Bool.false_le, and_true, hord]
      exact ⟨fun hle ↦ hle.trans (cs.bruhatStep_mul_simple s
          (cs.not_isRightDescent_iff.mp hnd₂ ▸ Nat.lt_succ_self _)).bruhatLE,
        fun hle ↦ by
          simpa [mul_assoc, cs.simple_mul_simple_self] using hle.bruhatLE_mul_simple hnd₁⟩
    · rw [cs.subexprProd_of_subexprLast_eq_true hl₁, cs.subexprProd_of_subexprLast_eq_false hl₂]
      have htf : ¬ (true ≤ false) := by decide
      simp only [htf, and_false, false_iff]
      exact fun hle ↦ hnot_mul _ (ih_mem _ hi₁).1 hnd₁ (hle.trans (ih_mem _ hi₂).2)
    · rw [cs.subexprProd_of_subexprLast_eq_true hl₁, cs.subexprProd_of_subexprLast_eq_true hl₂]
      simp only [le_refl, and_true, hord]
      refine ⟨fun hle ↦ hle.mul_simple_of_not_isRightDescent s hnd₂, fun hle ↦ ?_⟩
      have h1 := hle.mul_simple_of_isRightDescent s (cs.isRightDescent_mul_simple_iff_aux.mpr hnd₂)
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at h1
      simpa [mul_assoc, cs.simple_mul_simple_self] using h1.bruhatLE_mul_simple hnd₁

private lemma magic_step_isRightDescent {Q : List B} {s : B} {v w : W}
    (h : cs.IsMagicWord v w (Q ++ [s])) {σ₀ : Fin (Q ++ [s]).length → Bool}
    (hvs : cs.IsRightDescent v s) (hvnot : ¬ cs.BruhatLE v (w * cs.simple s))
    (hlast₀ : subexprLast σ₀ = true)
    (ih : cs.MagicSubexprProp Q (v * cs.simple s) (w * cs.simple s) (subexprInit σ₀)) :
    cs.MagicSubexprProp (Q ++ [s]) v w σ₀ := by
  have hws := ((cs.isReduced_append_singleton_iff_of_wordProd h.wordProd_eq).mp h.isReduced).2
  have hQred := (cs.isReduced_append_singleton_iff.mp h.isReduced).1
  have hQprod := cs.wordProd_prefix_of_append_singleton_aux h.wordProd_eq
  obtain ⟨ih_uniq, ih_ge, ih_mem, ih_ord⟩ := ih
  let _ : PartialOrder W := cs.bruhatPartialOrder
  let iso := cs.bruhatIntervalOrderIsoMulSimple hws hvs hvnot
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hvu huw
    have hmem_us :=
      cs.mem_Icc_bruhat_iff_aux.mp (iso ⟨u, cs.mem_Icc_bruhat_iff_aux.mpr ⟨hvu, huw⟩⟩).2
    rw [cs.bruhatIntervalOrderIsoMulSimple_apply] at hmem_us
    obtain ⟨τ, hτprod, hτuniq⟩ := ih_uniq (u * cs.simple s) hmem_us.1 hmem_us.2
    refine ⟨subexprSnoc (s := s) τ true, ?_, fun ρ hρprod ↦ ?_⟩
    · change cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) τ true) = u
      rw [cs.subexprProd_append_singleton_true, hτprod, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    · change cs.subexprProd (Q ++ [s]) ρ = u at hρprod
      have hl := cs.subexprLast_eq_true_of_not_bruhatLE hQred hQprod hvu hvnot hρprod
      have hi := hτuniq (subexprInit ρ)
        (cs.eq_mul_simple_aux ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hρprod))
      rw [← subexprSnoc_subexprInit_subexprLast ρ, hl, hi]
  · intro u hvu huw σ hσp
    have hmem_us :=
      cs.mem_Icc_bruhat_iff_aux.mp (iso ⟨u, cs.mem_Icc_bruhat_iff_aux.mpr ⟨hvu, huw⟩⟩).2
    rw [cs.bruhatIntervalOrderIsoMulSimple_apply] at hmem_us
    have hl := cs.subexprLast_eq_true_of_not_bruhatLE hQred hQprod hvu hvnot hσp
    rw [subexpr_le_iff_init_and_last, hlast₀, hl]
    exact ⟨ih_ge (u * cs.simple s) hmem_us.1 hmem_us.2 (subexprInit σ)
      (cs.eq_mul_simple_aux ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hσp)), le_rfl⟩
  · intro σ hσge
    obtain ⟨hi, hl⟩ := subexpr_le_iff_init_and_last.mp hσge
    rw [cs.subexprProd_of_subexprLast_eq_true (bool_eq_true_of_true_le (hlast₀ ▸ hl))]
    have hmem_back := cs.mem_Icc_bruhat_iff_aux.mp
      (iso.symm ⟨cs.subexprProd Q (subexprInit σ),
        cs.mem_Icc_bruhat_iff_aux.mpr (ih_mem _ hi)⟩).2
    rw [cs.bruhatIntervalOrderIsoMulSimple_symm_apply] at hmem_back
    exact hmem_back
  · intro σ₁ σ₂ h₁ h₂
    obtain ⟨hi₁, hl₁⟩ := subexpr_le_iff_init_and_last.mp h₁
    obtain ⟨hi₂, hl₂⟩ := subexpr_le_iff_init_and_last.mp h₂
    have hl₁' := bool_eq_true_of_true_le (hlast₀ ▸ hl₁)
    have hl₂' := bool_eq_true_of_true_le (hlast₀ ▸ hl₂)
    rw [subexpr_le_iff_init_and_last, hl₁', hl₂', cs.subexprProd_of_subexprLast_eq_true hl₁',
      cs.subexprProd_of_subexprLast_eq_true hl₂']
    simp only [le_refl, and_true]
    have hiso_iff := iso.symm.le_iff_le
      (x := ⟨cs.subexprProd Q (subexprInit σ₁), cs.mem_Icc_bruhat_iff_aux.mpr (ih_mem _ hi₁)⟩)
      (y := ⟨cs.subexprProd Q (subexprInit σ₂), cs.mem_Icc_bruhat_iff_aux.mpr (ih_mem _ hi₂)⟩)
    change @LE.le W cs.bruhatPartialOrder.toLE
        ((iso.symm ⟨cs.subexprProd Q (subexprInit σ₁), _⟩ : W))
        ((iso.symm ⟨cs.subexprProd Q (subexprInit σ₂), _⟩ : W)) ↔
      @LE.le W cs.bruhatPartialOrder.toLE (cs.subexprProd Q (subexprInit σ₁))
        (cs.subexprProd Q (subexprInit σ₂)) at hiso_iff
    rw [cs.bruhatPartialOrder_le_iff_aux, cs.bruhatPartialOrder_le_iff_aux,
      cs.bruhatIntervalOrderIsoMulSimple_symm_apply,
      cs.bruhatIntervalOrderIsoMulSimple_symm_apply] at hiso_iff
    exact (ih_ord (subexprInit σ₁) (subexprInit σ₂) hi₁ hi₂).trans hiso_iff.symm

private theorem magic_subexpr_structure (Q : List B) :
    ∀ {v w : W}, cs.IsMagicWord v w Q →
      ∀ {σ₀ : Fin Q.length → Bool}, cs.subexprProd Q σ₀ = v →
        cs.MagicSubexprProp Q v w σ₀ := by
  induction Q using List.reverseRecOn with
  | nil =>
    intro v w h σ₀ _
    obtain ⟨rfl, rfl⟩ := cs.isMagicWord_nil_iff.mp h
    refine ⟨fun u h1u hu1 ↦ ?_, fun _ _ _ _ _ i ↦ Fin.elim0 i,
      fun _ _ ↦ by simp [cs.bruhatLE_refl], fun σ₁ σ₂ _ _ ↦ by
        have heq : σ₁ = σ₂ := funext fun i ↦ Fin.elim0 i
        subst heq; simp [cs.bruhatLE_refl]⟩
    have hu : u = 1 := hu1.antisymm h1u
    subst hu
    exact ⟨Fin.elim0, by simp, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | append_singleton Q s ih =>
    intro v w h σ₀ hσ₀
    rcases h.isAlmostMagicWord.append_singleton_cases cs ⟨h.unique_subexpr_isReduced hσ₀, hσ₀⟩ with
      ⟨hvn, hlast₀⟩ | ⟨hvs, hvnot, hlast₀⟩
    · obtain ⟨hQ, -⟩ := h.prefix_of_not_isRightDescent cs hvn
      exact cs.magic_step_not_isRightDescent h hvn hlast₀
        (ih hQ ((cs.subexprProd_of_subexprLast_eq_false hlast₀).symm.trans hσ₀))
    · obtain ⟨-, hQ⟩ := h.prefix_of_isRightDescent cs hvs
      exact cs.magic_step_isRightDescent h hvs hvnot hlast₀
        (ih hQ (cs.eq_mul_simple_aux
          ((cs.subexprProd_of_subexprLast_eq_true hlast₀).symm.trans hσ₀)))

/-- Every element `u` in a Bruhat interval `[v, w]` admitting a magic word `Q` has a unique
subexpression in `Q` spelling `u`. -/
theorem IsMagicWord.existsUnique_subexprProd_of_mem_Icc {v w : W} {Q : List B}
    (h : cs.IsMagicWord v w Q) {u : W} (hvu : cs.BruhatLE v u) (huw : cs.BruhatLE u w) :
    ∃! σ : Fin Q.length → Bool, cs.subexprProd Q σ = u := by
  obtain ⟨σ₀, hσ₀, -⟩ := h.existsUnique_subexpr
  exact (cs.magic_subexpr_structure Q h hσ₀).1 u hvu huw

/-- Explicit order isomorphism from the upper Boolean subcube `{σ : Fin Q.length → Bool // σ₀ ≤ σ}`
to the Bruhat interval `Set.Icc v w`, sending `σ ↦ cs.subexprProd Q σ`. -/
noncomputable def IsMagicWord.subexprOrderIso {v w : W} {Q : List B}
    (h : cs.IsMagicWord v w Q) {σ₀ : Fin Q.length → Bool} (hσ₀ : cs.subexprProd Q σ₀ = v) :
    let _ : PartialOrder W := cs.bruhatPartialOrder
    {σ : Fin Q.length → Bool // σ₀ ≤ σ} ≃o Set.Icc v w := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  obtain ⟨huniq, hge, hmem, hord⟩ := cs.magic_subexpr_structure Q h hσ₀
  let f : {σ : Fin Q.length → Bool // σ₀ ≤ σ} → Set.Icc v w :=
    fun σ ↦ ⟨cs.subexprProd Q σ.1, cs.mem_Icc_bruhat_iff_aux.mpr (hmem σ.1 σ.2)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun u ↦ ?_⟩
    · have hm := hmem a.1 a.2
      obtain ⟨_, -, hu⟩ := huniq (cs.subexprProd Q a.1) hm.1 hm.2
      exact Subtype.ext ((hu a.1 rfl).trans (hu b.1 (congrArg Subtype.val hab).symm).symm)
    · have hu := cs.mem_Icc_bruhat_iff_aux.mp u.2
      obtain ⟨σ, hσ, -⟩ := huniq u.1 hu.1 hu.2
      exact ⟨⟨σ, hge u.1 hu.1 hu.2 σ hσ⟩, Subtype.ext hσ⟩
  refine { Equiv.ofBijective f hbij with map_rel_iff' := fun {a b} ↦ ?_ }
  change @LE.le W cs.bruhatPartialOrder.toLE (cs.subexprProd Q a.1) (cs.subexprProd Q b.1) ↔
    a.1 ≤ b.1
  rw [cs.bruhatPartialOrder_le_iff_aux]
  exact (hord a.1 b.1 a.2 b.2).symm

/-- Evaluation formula for `IsMagicWord.subexprOrderIso`. -/
@[simp]
theorem IsMagicWord.subexprOrderIso_apply {v w : W} {Q : List B}
    (h : cs.IsMagicWord v w Q) {σ₀ : Fin Q.length → Bool} (hσ₀ : cs.subexprProd Q σ₀ = v)
    (σ : {σ : Fin Q.length → Bool // σ₀ ≤ σ}) :
    (h.subexprOrderIso cs hσ₀ σ : W) = cs.subexprProd Q σ.1 := by rfl

/-- Applying `cs.subexprProd Q` to the inverse of `subexprOrderIso` recovers the element of
`Set.Icc v w`. -/
@[simp]
theorem IsMagicWord.subexprProd_subexprOrderIso_symm {v w : W} {Q : List B}
    (h : cs.IsMagicWord v w Q) {σ₀ : Fin Q.length → Bool} (hσ₀ : cs.subexprProd Q σ₀ = v)
    (u : let _ : PartialOrder W := cs.bruhatPartialOrder; Set.Icc v w) :
    let _ : PartialOrder W := cs.bruhatPartialOrder
    cs.subexprProd Q ((h.subexprOrderIso cs hσ₀).symm u).1 = u.1 := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  exact congrArg Subtype.val ((h.subexprOrderIso cs hσ₀).apply_symm_apply u)

private noncomputable def upperBoolOrderIso (n : ℕ) (σ₀ : Fin n → Bool) :
    {σ : Fin n → Bool // σ₀ ≤ σ} ≃o
      (Fin (Finset.univ.filter (fun i : Fin n ↦ σ₀ i = false)).card → Bool) := by
  let S := Finset.univ.filter (fun i : Fin n ↦ σ₀ i = false)
  let e : Fin S.card ≃ {i : Fin n // i ∈ S} := S.equivFin.symm
  have htrue_of_not_mem : ∀ {i : Fin n}, i ∉ S → σ₀ i = true := fun {i} hi ↦ by
    have hne : σ₀ i ≠ false := fun hf ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf⟩)
    cases h : σ₀ i <;> simp_all
  refine
    { toFun := fun σ k ↦ σ.1 (e k).1
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ S then f (e.symm ⟨i, hi⟩) else true, fun i ↦ by
          by_cases hi : i ∈ S
          · simp [hi, (Finset.mem_filter.mp hi).2]
          · simp [hi]⟩
      left_inv := fun σ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, bool_eq_true_of_true_le (htrue_of_not_mem hi ▸ σ.2 i)]
      right_inv := fun f ↦ funext fun k ↦ by simp [(e k).2]
      map_rel_iff' := fun {a b} ↦ ⟨fun h i ↦ by
          by_cases hi : i ∈ S
          · simpa using h (e.symm ⟨i, hi⟩)
          · have hb : b.1 i = true := bool_eq_true_of_true_le (htrue_of_not_mem hi ▸ b.2 i)
            rw [hb]; exact Bool.le_true _,
        fun h k ↦ h (e k).1⟩ }

private def boolCubeCastOrderIso {m n : ℕ} (h : m = n) :
    (Fin m → Bool) ≃o (Fin n → Bool) where
  toFun f i := f (i.cast h.symm)
  invFun g j := g (j.cast h)
  left_inv f := funext fun j ↦ by simp
  right_inv g := funext fun i ↦ by simp
  map_rel_iff' := fun {a b} ↦
    ⟨fun hab j ↦ by simpa using hab (j.cast h), fun hab i ↦ hab (i.cast h.symm)⟩

/-- **Main Boolean-interval order isomorphism**: if `Q` is a magic word for `[v, w]` in an
arbitrary Coxeter system `cs`, then `Set.Icc v w` (under `cs.bruhatPartialOrder`) is
order-isomorphic to the Boolean hypercube `Fin (cs.length w - cs.length v) → Bool`. -/
noncomputable def IsMagicWord.orderIsoBool {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    let _ : PartialOrder W := cs.bruhatPartialOrder
    Set.Icc v w ≃o (Fin (cs.length w - cs.length v) → Bool) := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  let σ₀ : Fin Q.length → Bool := Classical.choose h.existsUnique_subexpr.exists
  have hσ₀ : cs.subexprProd Q σ₀ = v := Classical.choose_spec h.existsUnique_subexpr.exists
  exact ((h.subexprOrderIso cs hσ₀).symm.trans (upperBoolOrderIso Q.length σ₀)).trans
    (boolCubeCastOrderIso (cs.card_false_eq_length_sub h hσ₀))

/-- **Every Bruhat interval admitting a magic word is a Boolean poset** (pure Coxeter-theoretic
proof for arbitrary Coxeter systems `cs : CoxeterSystem M W`). -/
theorem IsMagicWord.isBooleanBruhatInterval {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    cs.IsBooleanBruhatInterval v w :=
  ⟨h.orderIsoBool cs⟩

end BooleanInterval

/-! ### 2. Disjoint-Support Concatenation of Magic Words -/

section DisjointConcat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Disjoint-support concatenation**: if `Q₁` is magic for `[v₁, w₁]` and `Q₂` is magic for
`[v₂, w₂]` on disjoint index sets whose simple reflections commute pairwise, then `Q₁ ++ Q₂` is
magic for `[v₁ * v₂, w₁ * w₂]`. -/
theorem IsMagicWord.append_of_disjoint_commute {v₁ w₁ v₂ w₂ : W} {Q₁ Q₂ : List B}
    (h₁ : cs.IsMagicWord v₁ w₁ Q₁) (h₂ : cs.IsMagicWord v₂ w₂ Q₂)
    (hdisj : ∀ i ∈ Q₁, ∀ j ∈ Q₂, i ≠ j)
    (hcomm : ∀ i ∈ Q₁, ∀ j ∈ Q₂, cs.simple i * cs.simple j = cs.simple j * cs.simple i) :
    cs.IsMagicWord (v₁ * v₂) (w₁ * w₂) (Q₁ ++ Q₂) := by
  let I : Set B := {i : B | i ∈ Q₁}
  let J : Set B := {j : B | j ∈ Q₂}
  have hdisjIJ : Disjoint I J := Set.disjoint_left.mpr fun i hiI hiJ ↦ hdisj i hiI i hiJ rfl
  have hadjIJ : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j := by
    intro i hiI j hiJ hadj
    rw [CoxeterMatrix.graph_adj] at hadj
    have hsq : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      rw [sq, mul_assoc, ← mul_assoc (cs.simple j), ← hcomm i hiI j hiJ, mul_assoc,
        cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
    have hdvd : orderOf (cs.simple i * cs.simple j) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [cs.orderOf_simple_mul_simple] at hdvd
    have hne0 : M i j ≠ 0 := fun h0 ↦ absurd (zero_dvd_iff.mp (h0 ▸ hdvd)) (by decide)
    have hne1 : M i j ≠ 1 := M.off_diagonal i j hadj.1
    have hle : M i j ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact hadj.2 (by omega)
  have hsub_mem : ∀ (L : List B) (σ : Fin L.length → Bool),
      cs.subexprProd L σ ∈ cs.parabolic {i : B | i ∈ L} := fun L σ ↦ by
    rw [subexprProd_def]
    exact cs.wordProd_mem_parabolic fun _ hi ↦ (subexprWord_sublist L σ).subset hi
  have hred : cs.IsReduced (Q₁ ++ Q₂) := by
    rw [IsReduced, cs.wordProd_append, h₁.wordProd_eq, h₂.wordProd_eq,
      cs.length_mul_of_mem_parabolic_disjoint hdisjIJ
        (h₁.wordProd_eq ▸ cs.wordProd_mem_parabolic fun _ hi ↦ hi)
        (h₂.wordProd_eq ▸ cs.wordProd_mem_parabolic fun _ hj ↦ hj),
      ← h₁.wordProd_eq, ← h₂.wordProd_eq, h₁.isReduced.eq, h₂.isReduced.eq, List.length_append]
  obtain ⟨σ₁, hσ₁, huniq₁⟩ := h₁.existsUnique_subexpr
  obtain ⟨σ₂, hσ₂, huniq₂⟩ := h₂.existsUnique_subexpr
  rw [cs.isMagicWord_iff]
  refine ⟨hred, by rw [cs.wordProd_append, h₁.wordProd_eq, h₂.wordProd_eq],
    subexprAppend σ₁ σ₂, ?_, fun τ hτ ↦ ?_⟩
  · change cs.subexprProd (Q₁ ++ Q₂) (subexprAppend σ₁ σ₂) = v₁ * v₂
    rw [cs.subexprProd_append, hσ₁, hσ₂]
  · change cs.subexprProd (Q₁ ++ Q₂) τ = v₁ * v₂ at hτ
    rw [← subexprAppend_subexprLeft_subexprRight τ] at hτ ⊢
    rw [cs.subexprProd_append] at hτ
    let e := cs.parabolicDisjointMulEquiv hdisjIJ hadjIJ
    have heq : e (⟨cs.subexprProd Q₁ (subexprLeft τ), hsub_mem Q₁ _⟩,
        ⟨cs.subexprProd Q₂ (subexprRight τ), hsub_mem Q₂ _⟩) =
        e (⟨v₁, hσ₁ ▸ hsub_mem Q₁ σ₁⟩, ⟨v₂, hσ₂ ▸ hsub_mem Q₂ σ₂⟩) :=
      Subtype.ext (by simpa only [e, cs.parabolicDisjointMulEquiv_apply] using hτ)
    have hpair := e.injective heq
    rw [huniq₁ _ (congrArg (fun p : cs.parabolic I × cs.parabolic J ↦ (p.1 : W)) hpair),
      huniq₂ _ (congrArg (fun p : cs.parabolic I × cs.parabolic J ↦ (p.2 : W)) hpair)]

end DisjointConcat

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

open TauCeti

private lemma perm3_simple_eq_swap (i : Fin 2) :
    (permCoxeterSystem 3).simple i = Equiv.swap i.castSucc i.succ := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]

private lemma perm4_simple_eq_swap (i : Fin 3) :
    (permCoxeterSystem 4).simple i = Equiv.swap i.castSucc i.succ := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]

private lemma subexprProd_two_perm3 (a b : Fin 2) (σ : Fin [a, b].length → Bool) :
    (permCoxeterSystem 3).subexprProd [a, b] σ =
      (if σ 0 then Equiv.swap a.castSucc a.succ else 1) *
      (if σ 1 then Equiv.swap b.castSucc b.succ else 1) := by
  simp only [subexprProd_cons_eq, subexprProd_nil, Function.comp_apply,
    perm3_simple_eq_swap, mul_one]; rfl

private lemma subexprProd_five_perm4 (a b c d e : Fin 3) (σ : Fin [a, b, c, d, e].length → Bool) :
    (permCoxeterSystem 4).subexprProd [a, b, c, d, e] σ =
      (if σ 0 then Equiv.swap a.castSucc a.succ else 1) *
      (if σ 1 then Equiv.swap b.castSucc b.succ else 1) *
      (if σ 2 then Equiv.swap c.castSucc c.succ else 1) *
      (if σ 3 then Equiv.swap d.castSucc d.succ else 1) *
      (if σ 4 then Equiv.swap e.castSucc e.succ else 1) := by
  simp only [subexprProd_cons_eq, subexprProd_nil, Function.comp_apply,
    perm4_simple_eq_swap, mul_one, mul_assoc]; rfl

private lemma length_subexprWord_five (a b c d e : Fin 3) (σ : Fin [a, b, c, d, e].length → Bool) :
    (subexprWord [a, b, c, d, e] σ).length =
      (if σ 0 then 1 else 0) + ((if σ 1 then 1 else 0) + ((if σ 2 then 1 else 0) +
      ((if σ 3 then 1 else 0) + (if σ 4 then 1 else 0)))) := by
  simp only [length_subexprWord_cons, subexprWord_nil, List.length_nil, Function.comp_apply,
    add_zero]; rfl

/-- Explicit `S₃` separation witness showing that in
`CoxeterSystem.isMagicWord_append_singleton_iff_of_not_isRightDescent`, the hypothesis
`¬ cs.BruhatLE (v * cs.simple s) (w * cs.simple s)` is sharp: for `v = 1`, `w = s₀ s₁ s₀`,
`Q = [0, 1]`, and `s = 0` in `TauCeti.permCoxeterSystem 3`, we have `IsRightDescent w 0`,
`¬ IsRightDescent 1 0`, `IsMagicWord 1 (w * s₀) [0, 1]`, and `IsAlmostMagicWord 1 w [0, 1, 0]`,
yet `¬ IsMagicWord 1 w [0, 1, 0]`. -/
theorem not_isMagicWord_append_singleton_witness_perm3 :
    let cs := permCoxeterSystem 3
    let s₀ : Fin 2 := 0
    let s₁ : Fin 2 := 1
    let w : Equiv.Perm (Fin 3) := cs.wordProd [s₀, s₁, s₀]
    Nontrivial (Equiv.Perm (Fin 3)) ∧ cs.IsRightDescent w s₀ ∧ ¬ cs.IsRightDescent 1 s₀ ∧
    cs.IsMagicWord 1 (w * cs.simple s₀) [s₀, s₁] ∧
    cs.IsAlmostMagicWord 1 w ([s₀, s₁] ++ [s₀]) ∧ ¬ cs.IsMagicWord 1 w ([s₀, s₁] ++ [s₀]) := by
  let cs := permCoxeterSystem 3
  let s₀ : Fin 2 := 0
  let s₁ : Fin 2 := 1
  let w : Equiv.Perm (Fin 3) := cs.wordProd [s₀, s₁, s₀]
  have hred_w : cs.IsReduced [s₀, s₁, s₀] := by
    rw [IsReduced, permCoxeterSystem_length_eq_card_inversion]
    simp only [cs, permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.length_cons, List.length_nil,
      BraidGroup.transposition_eq_swap_castSucc_succ]; decide
  have hws : cs.IsRightDescent w s₀ :=
    ((cs.isReduced_append_singleton_iff_of_wordProd (Q := [s₀, s₁]) (s := s₀) rfl).mp hred_w).2
  have h1s : ¬ cs.IsRightDescent (1 : Equiv.Perm (Fin 3)) s₀ := cs.not_isRightDescent_one s₀
  have hmagic_Q : cs.IsMagicWord 1 (w * cs.simple s₀) [s₀, s₁] := by
    rw [cs.isMagicWord_iff]
    refine ⟨(cs.isReduced_append_singleton_iff (Q := [s₀, s₁]) (s := s₀)).mp hred_w |>.1,
      cs.wordProd_prefix_of_append_singleton_aux (Q := [s₀, s₁]) (s := s₀) rfl,
      fun _ ↦ false, cs.subexprProd_false [s₀, s₁], fun σ hσ ↦ ?_⟩
    change cs.subexprProd [s₀, s₁] σ = 1 at hσ
    rw [subexprProd_two_perm3] at hσ
    have h01 : σ 0 = false ∧ σ 1 = false := by
      cases h0 : σ 0 <;> cases h1 : σ 1
      · exact ⟨rfl, rfl⟩
      all_goals
        simp only [h0, h1, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one] at hσ
        exact absurd hσ (by decide)
    ext i; fin_cases i <;> [exact h01.1; exact h01.2]
  have hnot_magic : ¬ cs.IsMagicWord 1 w ([s₀, s₁] ++ [s₀]) := fun hm ↦ by
    obtain ⟨_, -, huniq⟩ := hm.existsUnique_subexpr
    let τ₁ : Fin ([s₀, s₁] ++ [s₀]).length → Bool := fun _ ↦ false
    let τ₂ : Fin ([s₀, s₁] ++ [s₀]).length → Bool := ![true, false, true]
    have h2 : cs.subexprProd ([s₀, s₁] ++ [s₀]) τ₂ = 1 := by
      change cs.subexprProd [s₀, s₁, s₀] τ₂ = 1
      simp only [subexprProd_cons_eq, subexprProd_nil, Function.comp_apply, τ₂,
        Matrix.cons_val_zero, Matrix.cons_val_succ, ↓reduceIte, Bool.false_eq_true, one_mul,
        mul_one, cs.simple_mul_simple_self]
    have h0 := congrFun ((huniq τ₁ (cs.subexprProd_false _)).trans (huniq τ₂ h2).symm)
      ⟨0, by decide⟩
    simp [τ₁, τ₂] at h0
  exact ⟨inferInstance, hws, h1s, hmagic_Q,
    (cs.isAlmostMagicWord_append_singleton_iff_of_not_isRightDescent hws h1s).mpr
      hmagic_Q.isAlmostMagicWord, hnot_magic⟩

/-- Concrete positive witness on `Equiv.Perm (Fin 4)`: the reduced word `[0, 2, 1, 0, 2]` is a
magic word for `[s₁, s₀ s₂ s₁ s₀ s₂]` in `TauCeti.permCoxeterSystem 4`, and consequently the
Bruhat interval `[s₁, s₀ s₂ s₁ s₀ s₂]` is a Boolean poset of dimension `4`. -/
theorem isMagicWord_witness_perm4 :
    let cs := permCoxeterSystem 4
    let Q : List (Fin 3) := [0, 2, 1, 0, 2]
    Nontrivial (Equiv.Perm (Fin 4)) ∧ cs.IsMagicWord (cs.simple 1) (cs.wordProd Q) Q ∧
    cs.IsBooleanBruhatInterval (cs.simple 1) (cs.wordProd Q) := by
  let cs := permCoxeterSystem 4
  let Q : List (Fin 3) := [0, 2, 1, 0, 2]
  have hred : cs.IsReduced Q := by
    rw [IsReduced, permCoxeterSystem_length_eq_card_inversion]
    simp only [Q, cs, permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.length_cons, List.length_nil,
      BraidGroup.transposition_eq_swap_castSucc_succ]; decide
  let σ₀ : Fin Q.length → Bool := ![false, false, true, false, false]
  have hmagic : cs.IsMagicWord (cs.simple 1) (cs.wordProd Q) Q := by
    rw [cs.isMagicWord_iff]
    refine ⟨hred, rfl, σ₀, ?_, fun σ hσ ↦ ?_⟩
    · change cs.subexprProd Q σ₀ = cs.simple 1
      rw [subexprProd_five_perm4, perm4_simple_eq_swap]; simp [σ₀]
    · change cs.subexprProd Q σ = cs.simple 1 at hσ
      rw [subexprProd_five_perm4, perm4_simple_eq_swap] at hσ
      have hbits : σ 0 = false ∧ σ 1 = false ∧ σ 2 = true ∧ σ 3 = false ∧ σ 4 = false := by
        cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
          cases h3 : σ 3 <;> cases h4 : σ 4
        all_goals first
          | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | (simp only [h0, h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one] at hσ;
             exact absurd hσ (by decide))
      ext i; fin_cases i <;> [exact hbits.1; exact hbits.2.1; exact hbits.2.2.1;
        exact hbits.2.2.2.1; exact hbits.2.2.2.2]
  exact ⟨inferInstance, hmagic, hmagic.isBooleanBruhatInterval cs⟩

/-- Concrete separation witness on `Equiv.Perm (Fin 4)`: the reduced word `[0, 1, 2, 1, 0]` is
almost magic, but not magic, for `[s₂, s₀ s₁ s₂ s₁ s₀]` in `TauCeti.permCoxeterSystem 4`. -/
theorem isAlmostMagicWord_not_isMagicWord_witness_perm4 :
    let cs := permCoxeterSystem 4
    let Q : List (Fin 3) := [0, 1, 2, 1, 0]
    cs.IsAlmostMagicWord (cs.simple 2) (cs.wordProd Q) Q ∧
    ¬ cs.IsMagicWord (cs.simple 2) (cs.wordProd Q) Q := by
  let cs := permCoxeterSystem 4
  let Q : List (Fin 3) := [0, 1, 2, 1, 0]
  have hred : cs.IsReduced Q := by
    rw [IsReduced, permCoxeterSystem_length_eq_card_inversion]
    simp only [Q, cs, permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.length_cons, List.length_nil,
      BraidGroup.transposition_eq_swap_castSucc_succ]; decide
  let σ₀ : Fin Q.length → Bool := ![false, false, true, false, false]
  let σ₁ : Fin Q.length → Bool := ![true, false, true, false, true]
  have hw₀ : subexprWord Q σ₀ = [2] := by
    simp only [Q, subexprWord_cons, subexprWord_nil, Function.comp_apply, σ₀]; decide
  have halmost : cs.IsAlmostMagicWord (cs.simple 2) (cs.wordProd Q) Q := by
    rw [cs.isAlmostMagicWord_iff]
    refine ⟨hred, rfl, σ₀, ⟨?_, ?_⟩, fun σ ⟨hσred, hσprod⟩ ↦ ?_⟩
    · rw [hw₀, IsReduced, cs.wordProd_singleton, cs.length_simple, List.length_singleton]
    · rw [subexprProd_def, hw₀, cs.wordProd_singleton]
    · have hlen1 : (subexprWord Q σ).length = 1 := by
        have := hσred.eq; rw [← subexprProd_def, hσprod, cs.length_simple] at this; exact this.symm
      rw [subexprProd_five_perm4, perm4_simple_eq_swap] at hσprod
      rw [length_subexprWord_five] at hlen1
      have hbits : σ 0 = false ∧ σ 1 = false ∧ σ 2 = true ∧ σ 3 = false ∧ σ 4 = false := by
        cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
          cases h3 : σ 3 <;> cases h4 : σ 4
        all_goals first
          | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | (simp only [h0, h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true] at hlen1;
             exact absurd hlen1 (by decide))
          | (simp only [h0, h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, one_mul,
               mul_one] at hσprod;
             exact absurd hσprod (by decide))
      ext i; fin_cases i <;> [exact hbits.1; exact hbits.2.1; exact hbits.2.2.1;
        exact hbits.2.2.2.1; exact hbits.2.2.2.2]
  have hnot : ¬ cs.IsMagicWord (cs.simple 2) (cs.wordProd Q) Q := fun hm ↦ by
    obtain ⟨_, -, huniq⟩ := hm.existsUnique_subexpr
    have h0 : cs.subexprProd Q σ₀ = cs.simple 2 := by
      rw [subexprProd_def, hw₀, cs.wordProd_singleton]
    have h1 : cs.subexprProd Q σ₁ = cs.simple 2 := by
      rw [subexprProd_five_perm4, perm4_simple_eq_swap]; simp only [σ₁]; decide
    have hbit := congrFun ((huniq σ₀ h0).trans (huniq σ₁ h1).symm) 0
    simp [σ₀, σ₁] at hbit
  exact ⟨halmost, hnot⟩

end Witnesses

end CoxeterSystem
