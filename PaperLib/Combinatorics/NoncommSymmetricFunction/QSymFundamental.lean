module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.QSymAlgebra
public import PaperLib.Combinatorics.Enumerative.PPartition.Specialization

/-!
# Fundamental Quasisymmetric Functions, $P$-Partition Realization, and Shuffle Multiplication

This module develops the descent composition of a labeled finite chain, the boundary-set
characterization of composition coarsening (`NSym.coarsens_iff_desPositions`), the chain
$P$-partition realization `NSym.gf_plainZ_fin_eq_fundamental` of Gessel's fundamental basis
`NSym.fundamentalQSymAlg`, and the shuffle multiplication formula
`NSym.fundamentalQSymAlg_mul_eq_sum_shuffles`.

## Main declarations

- **Descent compositions & coarsening boundaries**: `NSym.ascRunStep`,
  `NSym.descentCompOfList`, `NSym.descentComp`, `NSym.desPositions`,
  `NSym.coarsens_iff_desPositions`, `NSym.mem_desPositions_descentComp_iff`.
- **Chain $P$-partition realization & shuffle product**: `NSym.gf_plainZ_fin_eq_fundamental`,
  `NSym.fundamentalQSymAlg_mul_eq_sum_shuffles`.
-/

@[expose] public section

namespace NSym

open Finset PaperLib

/-! ### 1. Descent compositions and boundary characterization of coarsening -/

section DescentComposition

/-- Computes the descent composition of a list of elements in a preorder by splitting maximal
strictly increasing runs (starting a new part whenever adjacent entries do not increase strictly).
-/
def ascRunStep {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)] :
    A → ℕ+ → List A → List ℕ+
  | _, k, [] => [k]
  | x, k, y :: ys =>
    if x < y then ascRunStep y (k + 1) ys else k :: ascRunStep y 1 ys

/-- Descent composition of a list of elements in a linearly ordered set. -/
def descentCompOfList {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)] :
    List A → List ℕ+
  | [] => []
  | x :: xs => ascRunStep x 1 xs

/-- Descent composition of a finite labeled chain $\gamma : \mathrm{Fin}\,n \to A$. -/
def descentComp {n : ℕ} {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)]
    (γ : Fin n → A) : List ℕ+ :=
  descentCompOfList (List.ofFn γ)

theorem descentComp_def {n : ℕ} {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)]
    (γ : Fin n → A) : descentComp γ = descentCompOfList (List.ofFn γ) := rfl

@[simp] theorem descentCompOfList_nil {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] :
    descentCompOfList ([] : List A) = [] := rfl

private lemma compWeight_ascRunStep {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)]
    (x : A) (k : ℕ+) (xs : List A) :
    compWeight (ascRunStep x k xs) = (k : ℕ) + xs.length := by
  induction xs generalizing x k with
  | nil => simp [ascRunStep]
  | cons y ys ih =>
    rw [ascRunStep]
    split_ifs
    · rw [ih]; simp; omega
    · simp [compWeight_cons, ih]; omega

@[simp] theorem compWeight_descentCompOfList {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] (l : List A) :
    compWeight (descentCompOfList l) = l.length := by
  cases l with
  | nil => simp
  | cons x xs => simp only [descentCompOfList, compWeight_ascRunStep, PNat.val_ofNat,
      List.length_cons]; omega

@[simp] theorem compWeight_descentComp {n : ℕ} {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] (γ : Fin n → A) :
    compWeight (descentComp γ) = n := by
  rw [descentComp, compWeight_descentCompOfList, List.length_ofFn]

private lemma ascRunStep_ne_nil {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)]
    (x : A) (k : ℕ+) (xs : List A) : ascRunStep x k xs ≠ [] := by
  induction xs generalizing x k with
  | nil => simp [ascRunStep]
  | cons y ys ih => rw [ascRunStep]; split_ifs <;> simp [ih]

@[simp] theorem descentCompOfList_eq_nil_iff {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] {l : List A} :
    descentCompOfList l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons x xs => simp [descentCompOfList, ascRunStep_ne_nil]

@[simp] theorem descentComp_eq_nil_iff {n : ℕ} {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] {γ : Fin n → A} :
    descentComp γ = [] ↔ n = 0 := by
  rw [descentComp, descentCompOfList_eq_nil_iff, List.ofFn_eq_nil_iff]

/-- Boundary positions $1 \le k < |\alpha|$ separating consecutive parts of a strong composition
$\alpha$ (proper partial prefix sums of $\alpha$). -/
def desPositions : List ℕ+ → Finset ℕ
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => insert (a : ℕ) ((desPositions (b :: rest)).image (· + (a : ℕ)))

@[simp] theorem desPositions_nil : desPositions [] = ∅ := rfl

@[simp] theorem desPositions_singleton (a : ℕ+) : desPositions [a] = ∅ := rfl

theorem desPositions_cons_cons (a b : ℕ+) (rest : List ℕ+) :
    desPositions (a :: b :: rest) =
      insert (a : ℕ) ((desPositions (b :: rest)).image (· + (a : ℕ))) := rfl

private lemma pos_of_mem_desPositions :
    ∀ {α : List ℕ+} {k : ℕ}, k ∈ desPositions α → 0 < k ∧ k < compWeight α
  | [], _, hk => absurd hk (Finset.notMem_empty _)
  | [_], _, hk => absurd hk (Finset.notMem_empty _)
  | a :: b :: rest, k, hk => by
    rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image] at hk
    rcases hk with rfl | ⟨m, hm, rfl⟩
    · refine ⟨a.pos, ?_⟩
      simp only [compWeight_cons]
      have hb : 0 < (b : ℕ) := b.pos
      omega
    · have ih := pos_of_mem_desPositions hm
      simp only [compWeight_cons] at ih ⊢
      omega

private lemma lt_of_mem_image_add_desPositions (a : ℕ+) (α : List ℕ+) {k : ℕ}
    (hk : k ∈ (desPositions α).image (· + (a : ℕ))) : (a : ℕ) < k := by
  rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
  have := (pos_of_mem_desPositions hm).1
  omega

private lemma desPositions_merge_head (a b : ℕ+) (rest : List ℕ+) :
    desPositions ((a + b) :: rest) = (desPositions (a :: b :: rest)).erase (a : ℕ) := by
  cases rest with
  | nil => simp [desPositions_cons_cons]
  | cons c cs =>
    rw [desPositions_cons_cons, desPositions_cons_cons, desPositions_cons_cons]
    have hnot : (a : ℕ) ∉ ((insert (b : ℕ)
        ((desPositions (c :: cs)).image (· + (b : ℕ)))).image (· + (a : ℕ))) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, hm, hmEq⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · have := b.pos; omega
      · have := lt_of_mem_image_add_desPositions b (c :: cs) hm'; omega
    rw [Finset.erase_insert hnot, Finset.image_insert, Finset.image_image]
    congr 1
    · simp; omega
    · ext x; simp only [Finset.mem_image, Function.comp_apply, PNat.add_coe]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by omega⟩

private lemma coarsenStep_nil_loc {α : Type*} [Add α] (a : α) (S : Finset ℕ) :
    coarsenStep a [] S = [a] := rfl

private lemma coarsenStep_cons_loc {α : Type*} [Add α] (a b : α) (rest : List α) (S : Finset ℕ) :
    coarsenStep a (b :: rest) S =
      if 0 ∈ S then coarsenStep (a + b) rest (shiftSet S)
      else a :: coarsenStep b rest (shiftSet S) := rfl

private lemma coarsenComp_nil_loc (S : Finset (Fin 0)) : coarsenComp [] S = [] := rfl

private lemma coarsenComp_cons_loc (a : ℕ+) (rest : List ℕ+)
    (S : Finset (Fin ((a :: rest).length - 1))) :
    coarsenComp (a :: rest) S = coarsenStep a rest (S.image Fin.val) := rfl

private lemma coarsenStep_ne_nil_loc {α : Type*} [Add α] (a : α) (rest : List α)
    (S : Finset ℕ) : coarsenStep a rest S ≠ [] := by
  induction rest generalizing a S with
  | nil => exact List.cons_ne_nil _ _
  | cons b t ih =>
    rw [coarsenStep_cons_loc]; split_ifs <;> [exact ih _ _; exact List.cons_ne_nil _ _]

private lemma mem_shiftSet_loc {S : Finset ℕ} {k : ℕ} : k ∈ shiftSet S ↔ k + 1 ∈ S := by
  change k ∈ (S.filter (0 < ·)).image (· - 1) ↔ k + 1 ∈ S
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨m, ⟨hm, _⟩, hk⟩ ↦ by rwa [show k + 1 = m by omega],
    fun h ↦ ⟨k + 1, ⟨h, by omega⟩, by omega⟩⟩

private lemma coarsenStep_empty_loc {α : Type*} [Add α] (a : α) (rest : List α) :
    coarsenStep a rest ∅ = a :: rest := by
  induction rest generalizing a with
  | nil => rfl
  | cons b t ih =>
    have hsh : shiftSet ∅ = ∅ := by ext k; simp [mem_shiftSet_loc]
    rw [coarsenStep_cons_loc, ite_eq_right (Finset.notMem_empty 0), hsh, ih]

private lemma desPositions_coarsenStep_subset (a : ℕ+) (rest : List ℕ+) (S : Finset ℕ) :
    desPositions (coarsenStep a rest S) ⊆ desPositions (a :: rest) := by
  induction rest generalizing a S with
  | nil => rw [coarsenStep_nil_loc]
  | cons b t ih =>
    rw [coarsenStep_cons_loc]
    split_ifs
    · exact (ih (a + b) (shiftSet S)).trans (by
        rw [desPositions_merge_head]; exact Finset.erase_subset _ _)
    · cases hc : coarsenStep b t (shiftSet S) with
      | nil => exact absurd hc (coarsenStep_ne_nil_loc _ _ _)
      | cons c cs =>
        rw [desPositions_cons_cons, desPositions_cons_cons]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          rcases Finset.mem_image.mp hx' with ⟨m, hm, rfl⟩
          have hm' := ih b (shiftSet S) (hc ▸ hm)
          exact Finset.mem_image_of_mem _ hm'

private lemma coarsens_cons (a : ℕ+) {α β : List ℕ+} (h : Coarsens α β) :
    Coarsens (a :: α) (a :: β) := by
  rcases h with ⟨S, rfl⟩
  cases α with
  | nil =>
    rw [coarsenComp_nil_loc]
    exact coarsens_refl [a]
  | cons a' rest =>
    let emb : Fin ((a' :: rest).length - 1) ↪ Fin ((a :: a' :: rest).length - 1) :=
      ⟨fun i ↦ ⟨i.1 + 1, by simp⟩,
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    refine ⟨S.map emb, ?_⟩
    have h0 : 0 ∉ (S.map emb).image Fin.val := by simp [emb]
    have hsh : shiftSet ((S.map emb).image Fin.val) = S.image Fin.val := by
      ext k; rw [mem_shiftSet_loc]
      simp only [Finset.mem_image, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hik⟩; exact ⟨i, hi, by simp [emb] at hik; omega⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨emb i, ⟨i, hi, rfl⟩, by simp [emb]⟩
    rw [coarsenComp_cons_loc, coarsenComp_cons_loc, coarsenStep_cons_loc, ite_eq_right h0, hsh]

private lemma coarsens_merge_head (a b : ℕ+) (rest : List ℕ+) :
    Coarsens (a :: b :: rest) ((a + b) :: rest) := by
  let i0 : Fin ((a :: b :: rest).length - 1) := ⟨0, by simp⟩
  refine ⟨{i0}, ?_⟩
  have hsh : shiftSet (({i0} : Finset _).image Fin.val) = ∅ := by
    ext k; simp [mem_shiftSet_loc, i0]
  rw [coarsenComp_cons_loc, coarsenStep_cons_loc, ite_eq_left (by simp [i0]), hsh,
    coarsenStep_empty_loc]

private lemma coarsens_singleton_of_compWeight :
    ∀ {α : List ℕ+} {b : ℕ+}, α ≠ [] → compWeight α = (b : ℕ) → Coarsens α [b]
  | [], _, hne, _ => absurd rfl hne
  | [a], b, _, hw => by
    obtain rfl : a = b := PNat.coe_injective (by
      simpa only [compWeight_cons, compWeight_nil, add_zero] using hw)
    exact coarsens_refl [a]
  | a :: c :: rest, b, _, hw =>
    coarsens_trans (coarsens_merge_head a c rest)
      (coarsens_singleton_of_compWeight (List.cons_ne_nil _ _) (by
        simpa [compWeight_cons, add_assoc] using hw))

private lemma coarsens_of_desPositions_subset :
    ∀ (n : ℕ) (α β : List ℕ+), α.length = n → compWeight α = compWeight β →
      desPositions β ⊆ desPositions α → Coarsens α β := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β hlen hw hsub
    cases α with
    | nil =>
      simp only [compWeight_nil, eq_comm, compWeight_eq_zero_iff] at hw
      subst hw; exact coarsens_refl []
    | cons a rest =>
      cases β with
      | nil =>
        have ha : 0 < (a : ℕ) := a.pos
        simp only [compWeight_cons, compWeight_nil] at hw
        omega
      | cons b tail =>
        cases tail with
        | nil =>
          exact coarsens_singleton_of_compWeight (List.cons_ne_nil _ _) (by simpa using hw)
        | cons c cs =>
          cases rest with
          | nil =>
            have hb : (b : ℕ) ∈ desPositions [a] := hsub (Finset.mem_insert_self _ _)
            simp at hb
          | cons a' rest' =>
            have hb : (b : ℕ) ∈ desPositions (a :: a' :: rest') :=
              hsub (Finset.mem_insert_self _ _)
            rw [desPositions_cons_cons, Finset.mem_insert] at hb
            rcases hb with hba | hlt
            · obtain rfl : b = a := PNat.coe_injective hba
              have hsub' : desPositions (c :: cs) ⊆ desPositions (a' :: rest') := by
                intro m hm
                have hm1 : m + (b : ℕ) ∈ desPositions (b :: a' :: rest') :=
                  hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
                rw [desPositions_cons_cons, Finset.mem_insert] at hm1
                rcases hm1 with hbad | hm2
                · have := (pos_of_mem_desPositions hm).1; omega
                · rcases Finset.mem_image.mp hm2 with ⟨r, hr, hrEq⟩
                  rwa [show r = m by omega] at hr
              have hw' : compWeight (a' :: rest') = compWeight (c :: cs) := by
                simp only [compWeight_cons] at hw
                exact Nat.add_left_cancel hw
              exact coarsens_cons b (ih (a' :: rest').length (by rw [← hlen]; simp)
                (a' :: rest') (c :: cs) rfl hw' hsub')
            · have hab : (a : ℕ) < (b : ℕ) :=
                lt_of_mem_image_add_desPositions a (a' :: rest') hlt
              have ha_not : (a : ℕ) ∉ desPositions (b :: c :: cs) := by
                intro ha; rw [desPositions_cons_cons, Finset.mem_insert] at ha
                rcases ha with ha | ha'
                · omega
                · have := lt_of_mem_image_add_desPositions b (c :: cs) ha'; omega
              have hsub' : desPositions (b :: c :: cs) ⊆ desPositions ((a + a') :: rest') := by
                rw [desPositions_merge_head]
                exact Finset.subset_erase.mpr ⟨hsub, ha_not⟩
              have hw' : compWeight ((a + a') :: rest') = compWeight (b :: c :: cs) := by
                simpa [compWeight_cons, add_assoc] using hw
              exact coarsens_trans (coarsens_merge_head a a' rest')
                (ih ((a + a') :: rest').length (by rw [← hlen]; simp)
                  ((a + a') :: rest') (b :: c :: cs) rfl hw' hsub')

/-- A strong composition $\beta$ coarsens $\alpha$ if and only if they have the same total weight
and every descent boundary of $\beta$ is also a descent boundary of $\alpha$. -/
theorem coarsens_iff_desPositions {α β : List ℕ+} :
    Coarsens α β ↔ compWeight α = compWeight β ∧ desPositions β ⊆ desPositions α := by
  refine ⟨fun h ↦ ⟨(compWeight_eq_of_coarsens h).symm, ?_⟩, fun ⟨hw, hsub⟩ ↦
    coarsens_of_desPositions_subset α.length α β rfl hw hsub⟩
  rcases h with ⟨S, rfl⟩
  cases α with
  | nil => rw [coarsenComp_nil_loc]
  | cons a rest => exact desPositions_coarsenStep_subset a rest _

end DescentComposition

/-! ### 2. Plain $P$-partition realization and shuffle multiplication of $F_\alpha$ -/

section FundamentalShuffle

private def stepFun : (α : List ℕ+) → (Fin α.length → ℕ+) → Fin (compWeight α) → ℕ+
  | [], _, i => Fin.elim0 i
  | a :: rest, vs, i =>
    if _ : (i : ℕ) < (a : ℕ) then vs 0
    else stepFun rest (vs ∘ Fin.succ)
      ⟨(i : ℕ) - (a : ℕ), by
        have hi : (i : ℕ) < (a : ℕ) + compWeight rest := i.isLt
        omega⟩

private lemma stepFun_mem_range :
    ∀ (α : List ℕ+) (vs : Fin α.length → ℕ+) (i : Fin (compWeight α)),
      ∃ r : Fin α.length, stepFun α vs i = vs r
  | [], _, i => Fin.elim0 i
  | a :: rest, vs, i => by
    rw [stepFun]; split_ifs
    · exact ⟨0, rfl⟩
    · rcases stepFun_mem_range rest (vs ∘ Fin.succ) _ with ⟨r, hr⟩
      exact ⟨r.succ, hr⟩

private lemma stepFun_monotone :
    ∀ (α : List ℕ+) (vs : Fin α.length → ℕ+), Monotone vs → Monotone (stepFun α vs)
  | [], _, _, i => Fin.elim0 i
  | a :: rest, vs, hvs, i => by
    intro j hij
    rw [stepFun, stepFun]; split_ifs with hi hj hj
    · exact le_rfl
    · rcases stepFun_mem_range rest (vs ∘ Fin.succ) _ with ⟨r, hr⟩
      rw [hr]; exact hvs (Fin.zero_le _)
    · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hij) hj) hi
    · exact stepFun_monotone rest (vs ∘ Fin.succ)
        (fun _ _ h ↦ hvs (Fin.succ_le_succ_iff.mpr h)) (Fin.mk_le_mk.mpr (by omega))

private lemma stepFun_eq_succ_iff :
    ∀ (α : List ℕ+) (vs : Fin α.length → ℕ+), StrictMono vs →
      ∀ (i : Fin (compWeight α)) (hi : (i : ℕ) + 1 < compWeight α),
        stepFun α vs i = stepFun α vs ⟨(i : ℕ) + 1, hi⟩ ↔ (i : ℕ) + 1 ∉ desPositions α
  | [], _, _, _, hi => by simp only [compWeight_nil] at hi; omega
  | a :: rest, vs, hvs, i, hi => by
    by_cases hlt : (i : ℕ) + 1 < (a : ℕ)
    · have hi1 : (i : ℕ) < (a : ℕ) := by omega
      simp only [stepFun, hi1, hlt, ↓reduceDIte, true_iff]
      cases rest with
      | nil => simp
      | cons b rest' =>
        intro hm; rw [desPositions_cons_cons, Finset.mem_insert] at hm
        rcases hm with hm | hm
        · omega
        · have := lt_of_mem_image_add_desPositions a (b :: rest') hm; omega
    · by_cases heq : (i : ℕ) + 1 = (a : ℕ)
      · have hi1 : (i : ℕ) < (a : ℕ) := by omega
        cases rest with
        | nil => simp only [compWeight_cons, compWeight_nil, add_zero] at hi; omega
        | cons b rest' =>
          have hb : 0 < (b : ℕ) := b.pos
          have hsub : (i : ℕ) + 1 - (a : ℕ) = 0 := by omega
          rw [stepFun, stepFun, dite_eq_left hi1, dite_eq_right hlt]
          have hs0 : stepFun (b :: rest') (vs ∘ Fin.succ)
              ⟨(i : ℕ) + 1 - (a : ℕ), by simp only [compWeight_cons] at hi ⊢; omega⟩ = vs 1 := by
            rw [stepFun, dite_eq_left (by simp [hsub, hb])]; rfl
          rw [hs0]
          have hne : vs 0 ≠ vs 1 := (hvs (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))).ne
          have hmem : (i : ℕ) + 1 ∈ desPositions (a :: b :: rest') := by
            rw [heq, desPositions_cons_cons]; exact Finset.mem_insert_self _ _
          simp [hne, hmem]
      · have hge : (a : ℕ) ≤ (i : ℕ) := by omega
        have hi1 : ¬ ((i : ℕ) < (a : ℕ)) := by omega
        cases rest with
        | nil => simp only [compWeight_cons, compWeight_nil, add_zero] at hi; omega
        | cons b rest' =>
          rw [stepFun, stepFun, dite_eq_right hi1, dite_eq_right hlt]
          have ih := stepFun_eq_succ_iff (b :: rest') (vs ∘ Fin.succ)
            (hvs.comp Fin.strictMono_succ) ⟨(i : ℕ) - (a : ℕ), by
              simp only [compWeight_cons] at hi ⊢; omega⟩
            (by simp only [compWeight_cons] at hi ⊢; omega)
          have hsucc : (⟨(i : ℕ) + 1 - (a : ℕ), by
              simp only [compWeight_cons] at hi ⊢; omega⟩ : Fin (compWeight (b :: rest'))) =
              ⟨(i : ℕ) - (a : ℕ) + 1, by simp only [compWeight_cons] at hi ⊢; omega⟩ := by
            ext; dsimp; omega
          rw [hsucc, ih]
          constructor <;> intro hn hm
          · rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image] at hm
            rcases hm with h | ⟨m, hm, hmEq⟩
            · omega
            · apply hn; rwa [show (i : ℕ) - (a : ℕ) + 1 = m by omega]
          · apply hn
            rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image]
            right; exact ⟨(i : ℕ) - (a : ℕ) + 1, hm, by omega⟩

private lemma monWeight_stepFun :
    ∀ (α : List ℕ+) (vs : Fin α.length → ℕ+),
      (∑ i : Fin (compWeight α), Finsupp.single (stepFun α vs i) 1) =
        ∑ r : Fin α.length, Finsupp.single (vs r) (α[r] : ℕ)
  | [], _ => by simp
  | a :: rest, vs => by
    change (∑ i : Fin ((a : ℕ) + compWeight rest),
        Finsupp.single (stepFun (a :: rest) vs i) 1) =
      ∑ r : Fin (a :: rest).length, Finsupp.single (vs r) ((a :: rest)[r] : ℕ)
    rw [Fin.sum_univ_add]
    have hL : (∑ i : Fin (a : ℕ),
        Finsupp.single (stepFun (a :: rest) vs (Fin.castAdd (compWeight rest) i)) 1) =
        Finsupp.single (vs 0) (a : ℕ) := by
      ext x
      have hconst : ∀ i : Fin (a : ℕ),
          stepFun (a :: rest) vs (Fin.castAdd (compWeight rest) i) = vs 0 := fun i ↦ by
        simp [stepFun, i.isLt]
      simp [hconst, Finsupp.single_apply]
    have hR : (∑ j : Fin (compWeight rest),
        Finsupp.single (stepFun (a :: rest) vs (Fin.natAdd (a : ℕ) j)) 1) =
        ∑ r : Fin rest.length, Finsupp.single (vs r.succ) (rest[r] : ℕ) := by
      have hstep : ∀ j : Fin (compWeight rest),
          stepFun (a :: rest) vs (Fin.natAdd (a : ℕ) j) = stepFun rest (vs ∘ Fin.succ) j :=
        fun j ↦ by
          change (if _ : ((Fin.natAdd (a : ℕ) j : Fin ((a : ℕ) + compWeight rest)) : ℕ) < (a : ℕ)
            then vs 0 else stepFun rest (vs ∘ Fin.succ) _) = _
          have hval : ((Fin.natAdd (a : ℕ) j : Fin ((a : ℕ) + compWeight rest)) : ℕ) =
              (a : ℕ) + (j : ℕ) := Fin.val_natAdd (a : ℕ) j
          rw [dite_eq_right (by omega)]
          exact congrArg (stepFun rest (vs ∘ Fin.succ)) (Fin.ext (by
            change ((Fin.natAdd (a : ℕ) j : Fin ((a : ℕ) + compWeight rest)) : ℕ) - (a : ℕ) =
              (j : ℕ)
            omega))
      simp_rw [hstep]
      exact monWeight_stepFun rest (vs ∘ Fin.succ)
    have hRHS : (∑ r : Fin (a :: rest).length, Finsupp.single (vs r) ((a :: rest)[r] : ℕ)) =
        Finsupp.single (vs 0) ((a :: rest)[0] : ℕ) +
          ∑ r : Fin rest.length, Finsupp.single (vs r.succ) ((a :: rest)[r.succ] : ℕ) :=
      Fin.sum_univ_succ _
    rw [hRHS]
    exact congrArg₂ (· + ·) hL hR

private lemma weakInc_le_of_monWeight {n : ℕ} {f g : Fin n → ℕ+}
    (hf : Monotone f) (hg : Monotone g)
    (hwt : (∑ i : Fin n, Finsupp.single (f i) 1) = ∑ i : Fin n, Finsupp.single (g i) 1) :
    ∀ i : Fin n, f i ≤ g i := by
  have hcount : ∀ a : ℕ+, (Finset.univ.filter (fun j ↦ f j < a)).card =
      (Finset.univ.filter (fun j ↦ g j < a)).card := fun a ↦ by
    have hpt : ∀ x : ℕ+, (Finset.univ.filter (fun j ↦ f j = x)).card =
        (Finset.univ.filter (fun j ↦ g j = x)).card := fun x ↦ by
      simpa [Finset.sum_apply', Finsupp.single_apply] using
        congrArg (fun v : ℕ+ →₀ ℕ ↦ v x) hwt
    let S : Finset ℕ+ := (Finset.univ.image f ∪ Finset.univ.image g).filter (· < a)
    have hsplit : ∀ h : Fin n → ℕ+,
        (∀ j, h j ∈ Finset.univ.image f ∪ Finset.univ.image g) →
        Finset.univ.filter (fun j ↦ h j < a) =
          S.biUnion (fun x ↦ Finset.univ.filter (fun j ↦ h j = x)) := fun h hh ↦ by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      exact ⟨fun hj ↦ ⟨h j, ⟨hh j, hj⟩, rfl⟩, fun ⟨_, hx, hxj⟩ ↦ hxj ▸ hx.2⟩
    rw [hsplit f (fun j ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ j))),
      hsplit g (fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ j))),
      Finset.card_biUnion, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ ↦ hpt x
    all_goals
      intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
  intro i
  by_contra hlt
  push Not at hlt
  have hc := hcount (f i)
  have hsub1 : (Finset.univ.filter (fun j ↦ f j < f i)) ⊆ Finset.Iio i := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun hij ↦ (hf hij).not_gt hj)
  have hsub2 : Finset.Iic i ⊆ Finset.univ.filter (fun j ↦ g j < f i) := fun j hj ↦ by
    simp only [Finset.mem_Iic] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hg hj).trans_lt hlt
  have h1 : (Finset.univ.filter (fun j ↦ f j < f i)).card ≤ i.1 :=
    (Finset.card_le_card hsub1).trans_eq (Fin.card_Iio i)
  have h2 : i.1 + 1 ≤ (Finset.univ.filter (fun j ↦ g j < f i)).card :=
    (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub2)
  omega

private lemma weakInc_eq_of_monWeight {n : ℕ} {f g : Fin n → ℕ+}
    (hf : Monotone f) (hg : Monotone g)
    (hwt : (∑ i : Fin n, Finsupp.single (f i) 1) = ∑ i : Fin n, Finsupp.single (g i) 1) :
    f = g :=
  funext fun i ↦ le_antisymm (weakInc_le_of_monWeight hf hg hwt i)
    (weakInc_le_of_monWeight hg hf hwt.symm i)

private lemma mem_desPositions_ascRunStep {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] :
    ∀ (xs : List A) (x : A) (k : ℕ+) (m : ℕ),
      m ∈ desPositions (ascRunStep x k xs) ↔
        ∃ (r : ℕ) (_hr : r < xs.length), m = (k : ℕ) + r ∧
          ¬ ((if _hr0 : r = 0 then x else xs[r - 1]'(by omega)) < xs[r])
  | [], _, _, _ => by simp [ascRunStep]
  | y :: ys, x, k, m => by
    rw [ascRunStep]; split_ifs with hxy
    · rw [mem_desPositions_ascRunStep ys y (k + 1) m]
      constructor
      · rintro ⟨r, hr, rfl, hnot⟩
        refine ⟨r + 1, by simp [hr], by simp; omega, ?_⟩
        cases r with
        | zero => simpa using hnot
        | succ s => simpa using hnot
      · rintro ⟨r, hr, rfl, hnot⟩
        cases r with
        | zero => exact absurd hxy (by simpa using hnot)
        | succ s =>
          refine ⟨s, Nat.lt_of_succ_lt_succ hr, by simp; omega, ?_⟩
          cases s with
          | zero => simpa using hnot
          | succ t => simpa using hnot
    · cases hc : ascRunStep y 1 ys with
      | nil => exact absurd hc (ascRunStep_ne_nil _ _ _)
      | cons c cs =>
        rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image, ← hc]
        constructor
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact ⟨0, by simp, rfl, hxy⟩
          · rcases (mem_desPositions_ascRunStep ys y 1 s).mp hs with ⟨r, hr, rfl, hnot⟩
            refine ⟨r + 1, by simp [hr], by simp; omega, ?_⟩
            cases r with
            | zero => simpa using hnot
            | succ t => simpa using hnot
        · rintro ⟨r, hr, rfl, hnot⟩
          cases r with
          | zero => left; simp
          | succ s =>
            right
            refine ⟨1 + s, (mem_desPositions_ascRunStep ys y 1 (1 + s)).mpr
              ⟨s, Nat.lt_of_succ_lt_succ hr, rfl, ?_⟩, by omega⟩
            cases s with
            | zero => simpa using hnot
            | succ t => simpa using hnot

/-- Characterization of the boundary positions of `descentComp γ`: a positive index `m` lies in
`desPositions (descentComp γ)` iff `m = i + 1` for some `i` with `¬ (γ i < γ (i + 1))`. -/
theorem mem_desPositions_descentComp_iff {n : ℕ} {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] (γ : Fin n → A) (m : ℕ) :
    m ∈ desPositions (descentComp γ) ↔
      ∃ (i : Fin n) (hi : (i : ℕ) + 1 < n),
        m = (i : ℕ) + 1 ∧ ¬ (γ i < γ ⟨(i : ℕ) + 1, hi⟩) := by
  cases n with
  | zero =>
    simp only [descentComp, List.ofFn_zero, descentCompOfList_nil, desPositions_nil,
      Finset.notMem_empty, false_iff]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ k =>
    rw [descentComp, List.ofFn_succ, descentCompOfList, mem_desPositions_ascRunStep]
    simp only [List.length_ofFn, PNat.val_ofNat]
    constructor
    · rintro ⟨r, hr, rfl, hnot⟩
      refine ⟨⟨r, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      cases r with
      | zero => simpa using hnot
      | succ s => simpa [List.getElem_ofFn] using hnot
    · rintro ⟨i, hi, rfl, hnot⟩
      refine ⟨i.1, by omega, by omega, ?_⟩
      split_ifs with h0
      · have hi0 : i = 0 := Fin.ext h0
        simpa [hi0, List.getElem_ofFn] using hnot
      · have his : (⟨i.1 - 1, by omega⟩ : Fin k).succ = i := Fin.ext (by dsimp; omega)
        have his1 : (⟨i.1, by omega⟩ : Fin k).succ = ⟨i.1 + 1, hi⟩ := Fin.ext rfl
        simpa [List.getElem_ofFn, his, his1] using hnot

/-- **Chain $P$-partition realization of $F_{\mathrm{des}(\gamma)}$**: for any finite chain labeling
`γ : Fin n → A` into a linear order `A` and any commutative ring `R`, the plain $([n], \gamma)$-
partition generating series equals the image of `fundamentalQSymAlg (descentComp γ)` in
`MvPowerSeries ℕ+ R`. -/
theorem gf_plainZ_fin_eq_fundamental (R : Type*) [CommRing R] {n : ℕ} {A : Type*}
    [LinearOrder A] (γ : Fin n → A) :
    PPartition.gf R PPartition.plainZ γ =
      qsymToMvPowerSeries R (fundamentalQSymAlg (descentComp γ)) := by
  classical
  ext d
  rw [PPartition.gf_coeff, coeff_qsymToMvPowerSeries, coeffMAlg_fundamentalQSymAlg]
  by_cases hd : monDegree d = n
  · have hcw : compWeight (compOfExponent d) = n := by rw [compWeight_compOfExponent, hd]
    let vs := d.support.orderEmbOfFin (length_compOfExponent d).symm
    let g₀ : Fin n → ℕ+ := fun i ↦
      stepFun (compOfExponent d) vs ⟨i.1, by rw [hcw]; exact i.2⟩
    have hg₀_mono : Monotone g₀ := fun i j hij ↦
      stepFun_monotone _ vs (fun _ _ h ↦ vs.strictMono.monotone h)
        (Fin.mk_le_mk.mpr hij)
    have hg₀_wt : (∑ i : Fin n, Finsupp.single (g₀ i) 1) = d := by
      let e : Fin n ≃ Fin (compWeight (compOfExponent d)) := finCongr hcw.symm
      have h1 : (∑ i : Fin n, Finsupp.single (g₀ i) 1) =
          ∑ j : Fin (compWeight (compOfExponent d)),
            Finsupp.single (stepFun (compOfExponent d) vs j) 1 :=
        Fintype.sum_equiv e _ _ fun i ↦ rfl
      rw [h1, monWeight_stepFun]
      exact (eq_sum_orderEmbOfFin d).symm
    let f₀ : Fin n → PPartition.plainZ :=
      fun i ↦ ⟨PPartition.Signed.pos (g₀ i), PPartition.pos_mem_plainZ (g₀ i)⟩
    have hf₀_wt : PPartition.monWeight (fun i ↦ (f₀ i).1) = d := hg₀_wt
    have hiff : PPartition.IsZPartition PPartition.plainZ γ f₀ ↔
        Coarsens (compOfExponent d) (descentComp γ) := by
      rw [coarsens_iff_desPositions]
      simp only [compWeight_compOfExponent, compWeight_descentComp, hd, true_and,
        PPartition.isZPartition_fin_iff]
      have hleft : (∀ i : Fin n, (hi : (i : ℕ) + 1 < n) →
            (f₀ i).1 ≤ (f₀ ⟨(i : ℕ) + 1, hi⟩).1 ∧
            (∀ k, (f₀ i).1 = PPartition.Signed.pos k →
              (f₀ ⟨(i : ℕ) + 1, hi⟩).1 = PPartition.Signed.pos k →
              γ i < γ ⟨(i : ℕ) + 1, hi⟩) ∧
            (∀ k, (f₀ i).1 = PPartition.Signed.neg k →
              (f₀ ⟨(i : ℕ) + 1, hi⟩).1 = PPartition.Signed.neg k →
              γ ⟨(i : ℕ) + 1, hi⟩ < γ i)) ↔
          ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) →
            ¬ (γ i < γ ⟨(i : ℕ) + 1, hi⟩) →
            g₀ i ≠ g₀ ⟨(i : ℕ) + 1, hi⟩ := by
        constructor
        · intro H i hi hnot heq
          exact hnot ((H i hi).2.1 (g₀ i) rfl (congrArg PPartition.Signed.pos heq.symm))
        · intro H i hi
          refine ⟨PPartition.Signed.pos_le_pos_iff.mpr (hg₀_mono (Nat.le_succ _)),
            fun k hk1 hk2 ↦ ?_, fun k hk1 _ ↦ absurd hk1 (PPartition.Signed.pos_ne_neg _ _)⟩
          have heq : g₀ i = g₀ ⟨(i : ℕ) + 1, hi⟩ :=
            (PPartition.Signed.pos_inj.mp hk1).trans (PPartition.Signed.pos_inj.mp hk2).symm
          by_contra hnot
          exact H i hi hnot heq
      rw [hleft]
      constructor
      · intro H m hm
        rcases (mem_desPositions_descentComp_iff γ m).mp hm with ⟨i, hi, rfl, hnot⟩
        let i' : Fin (compWeight (compOfExponent d)) := ⟨i.1, by rw [hcw]; exact i.2⟩
        have hi' : (i' : ℕ) + 1 < compWeight (compOfExponent d) := by dsimp [i']; rw [hcw]; exact hi
        have hneq : stepFun (compOfExponent d) vs i' ≠
            stepFun (compOfExponent d) vs ⟨(i' : ℕ) + 1, hi'⟩ := H i hi hnot
        exact not_not.mp
          ((stepFun_eq_succ_iff (compOfExponent d) vs vs.strictMono i' hi').not.mp hneq)
      · intro H i hi hnot
        have hm : (i : ℕ) + 1 ∈ desPositions (descentComp γ) :=
          (mem_desPositions_descentComp_iff γ _).mpr ⟨i, hi, rfl, hnot⟩
        have hmem := H hm
        let i' : Fin (compWeight (compOfExponent d)) := ⟨i.1, by rw [hcw]; exact i.2⟩
        have hi' : (i' : ℕ) + 1 < compWeight (compOfExponent d) := by dsimp [i']; rw [hcw]; exact hi
        exact (stepFun_eq_succ_iff (compOfExponent d) vs vs.strictMono i' hi').not.mpr
          (not_not.mpr hmem)
    have fun_eq_f₀ : ∀ f : Fin n → PPartition.plainZ,
        PPartition.IsZPartition PPartition.plainZ γ f →
        PPartition.monWeight (fun i ↦ (f i).1) = d → f = f₀ := fun f hf hwt ↦ by
      have hmono : Monotone (fun j ↦ (f j).1.val) := fun x y hxy ↦ by
        have hle := hf.le_of_le hxy
        have hx : (f x).1 = PPartition.Signed.pos (f x).1.val :=
          PPartition.Signed.ext rfl (PPartition.mem_plainZ_iff.mp (f x).2)
        have hy : (f y).1 = PPartition.Signed.pos (f y).1.val :=
          PPartition.Signed.ext rfl (PPartition.mem_plainZ_iff.mp (f y).2)
        exact PPartition.Signed.pos_le_pos_iff.mp (hx ▸ hy ▸ hle)
      have hwt' : (∑ j : Fin n, Finsupp.single (f j).1.val 1) = d := by
        simpa [PPartition.monWeight_def] using hwt
      exact funext fun i ↦ Subtype.ext <|
        PPartition.Signed.ext (congrFun (weakInc_eq_of_monWeight hmono hg₀_mono
          (hwt'.trans hg₀_wt.symm)) i) (PPartition.mem_plainZ_iff.mp (f i).2)
    by_cases hc : Coarsens (compOfExponent d) (descentComp γ)
    · have hf₀ : PPartition.IsZPartition PPartition.plainZ γ f₀ := hiff.mpr hc
      have : Unique {f : Fin n → PPartition.plainZ //
          PPartition.IsZPartition PPartition.plainZ γ f ∧
          PPartition.monWeight (fun i ↦ (f i).1) = d} :=
        { default := ⟨f₀, hf₀, hf₀_wt⟩
          uniq := fun f ↦ Subtype.ext (fun_eq_f₀ f.1 f.2.1 f.2.2) }
      rw [Nat.card_unique, Nat.cast_one, ite_eq_left hc]
    · have : IsEmpty {f : Fin n → PPartition.plainZ //
          PPartition.IsZPartition PPartition.plainZ γ f ∧
          PPartition.monWeight (fun i ↦ (f i).1) = d} :=
        ⟨fun f ↦ hc (hiff.mp (fun_eq_f₀ f.1 f.2.1 f.2.2 ▸ f.2.1))⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero, ite_eq_right hc]
  · have hnc : ¬ Coarsens (compOfExponent d) (descentComp γ) := fun hc ↦ by
      have hw := compWeight_eq_of_coarsens hc
      rw [compWeight_compOfExponent, compWeight_descentComp] at hw
      exact hd hw.symm
    have : IsEmpty {f : Fin n → PPartition.plainZ //
        PPartition.IsZPartition PPartition.plainZ γ f ∧
        PPartition.monWeight (fun i ↦ (f i).1) = d} := ⟨fun f ↦ by
      have hdeg := congrArg monDegree f.2.2
      rw [PPartition.monWeight_def] at hdeg
      have hsum : monDegree (∑ i : Fin n, Finsupp.single (f.1 i).1.val 1) = n := by
        have hsum' : ∀ s : Finset (Fin n),
            monDegree (∑ i ∈ s, Finsupp.single (f.1 i).1.val 1) = s.card := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, monDegree_add, monDegree_single, ih,
              Finset.card_insert_of_notMem ha]; omega
        simpa using hsum' Finset.univ
      exact hd (hdeg.symm.trans hsum)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, ite_eq_right hnc]

/-- **Fundamental shuffle multiplication formula**: for any injective labeling
$\gamma : \mathrm{Fin}\, n \oplus \mathrm{Fin}\, m \to A$ into a linear order $A$, the product of
fundamental quasisymmetric functions $F_{\mathrm{des}(\gamma \circ \mathrm{inl})} \cdot
F_{\mathrm{des}(\gamma \circ \mathrm{inr})}$ equals $\sum_{e} F_{\mathrm{des}(\gamma \circ e)}$
over all $(n, m)$-shuffles $e$. -/
theorem fundamentalQSymAlg_mul_eq_sum_shuffles (R : Type*) [CommRing R] {n m : ℕ} {A : Type*}
    [LinearOrder A] [Fintype {e : Fin (n + m) ≃ Fin n ⊕ Fin m // e.IsLinearExtension}]
    {γ : Fin n ⊕ Fin m → A} (hγ : Function.Injective γ) :
    (fundamentalQSymAlg (descentComp (γ ∘ Sum.inl)) : QSymAlgebra R) *
        fundamentalQSymAlg (descentComp (γ ∘ Sum.inr)) =
      ∑ e : {e : Fin (n + m) ≃ Fin n ⊕ Fin m // e.IsLinearExtension},
        fundamentalQSymAlg (descentComp (γ ∘ e.1)) := by
  apply qsymToMvPowerSeries_injective
  rw [qsymToMvPowerSeries_mul, ← gf_plainZ_fin_eq_fundamental, ← gf_plainZ_fin_eq_fundamental,
    PPartition.gf_fin_sum_eq_sum_shuffles R PPartition.plainZ hγ, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ gf_plainZ_fin_eq_fundamental R (γ ∘ e.1)

end FundamentalShuffle

end NSym
