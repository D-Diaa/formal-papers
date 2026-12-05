module

public import PaperLib.Combinatorics.BlockDesign.SetGroupDivisible

/-!
# Nonexistence of a Uniform $4$-GDD of Type $2^6 5^1$

Proof (`BlockDesign.not_exists_isUniformSetGDD_four_six_five`) that no uniform $4$-GDD of
exponential group type $2^6 5^1$ exists on any ground type `X` (in particular on `Fin 17`).

Deleting each point of the $5$-element group $G_0$ from the $4$ blocks containing it induces $5$
pairwise compatible parallel classes of $4$ disjoint transverse triples on
$X \setminus G_0 \cong \mathrm{Fin}\, 6 \times \mathrm{Fin}\, 2$. Normalizing under class
permutations and the fiber-preserving wreath group fixing `(0, 0)` reduces the $5$ triples through
`(0, 0)` to three canonical seeds (`C_5` and two orientations of `C_3 ⊔ 2 K_2`), none of which
extends to $5$ compatible parallel classes.

## Main declarations

- `BlockDesign.not_exists_isUniformSetGDD_four_six_five`: nonexistence of a uniform $4$-GDD of
  exponential type $2^6 5^1$ on any ground type `X`.
- `BlockDesign.not_exists_isUniformSetGDD_four_six_five_fin`: specialization refuting existence on
  `Fin 17`.
-/

open Finset

namespace BlockDesign

section SixFiveNonexistence

local notation "Pt" => Fin 6 × Fin 2

private structure IsFiveClasses (P : Fin 5 → Finset (Finset Pt)) : Prop where
  card_class (j : Fin 5) : #(P j) = 4
  card_triple {j : Fin 5} {T : Finset Pt} : T ∈ P j → #T = 3
  transverse {j : Fin 5} {T : Finset Pt} : T ∈ P j → ∀ i : Fin 6, ¬ ((i, 0) ∈ T ∧ (i, 1) ∈ T)
  covers (j : Fin 5) (p : Pt) : ∃ T ∈ P j, p ∈ T
  disjoint_in_class {j : Fin 5} {T₁ T₂ : Finset Pt} :
    T₁ ∈ P j → T₂ ∈ P j → T₁ ≠ T₂ → Disjoint T₁ T₂
  inter_le_one {j₁ j₂ : Fin 5} {T₁ T₂ : Finset Pt} :
    T₁ ∈ P j₁ → T₂ ∈ P j₂ → j₁ ≠ j₂ → #(T₁ ∩ T₂) ≤ 1

private def ptIdx (p : Pt) : ℕ := 2 * p.1.1 + p.2.1

private lemma ptIdx_lt (p : Pt) : ptIdx p < 12 := by dsimp [ptIdx]; omega

private lemma ptIdx_inj : Function.Injective ptIdx := fun p q h ↦ by revert p q h; decide

private def maskOfList (L : List Pt) : ℕ := L.foldr (fun p acc ↦ 2 ^ ptIdx p ||| acc) 0

private noncomputable def maskOf (T : Finset Pt) : ℕ := maskOfList T.toList

private lemma testBit_maskOf (T : Finset Pt) (n : ℕ) :
    (maskOf T).testBit n = true ↔ ∃ p ∈ T, ptIdx p = n := by
  suffices ∀ L : List Pt, (maskOfList L).testBit n = true ↔ ∃ p ∈ L, ptIdx p = n by
    simpa [maskOf] using this T.toList
  intro L; induction L with
  | nil => simp [maskOfList]
  | cons p L ih =>
    rw [maskOfList, List.foldr_cons, ← maskOfList]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih,
      List.mem_cons, exists_eq_or_imp]

private lemma testBit_maskOf_ptIdx (T : Finset Pt) (p : Pt) :
    (maskOf T).testBit (ptIdx p) = true ↔ p ∈ T := by
  rw [testBit_maskOf]; exact ⟨fun ⟨q, hq, hqp⟩ ↦ ptIdx_inj hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

private lemma maskOf_triple_eq (p q r : Pt) :
    maskOf {p, q, r} = 2 ^ ptIdx p ||| 2 ^ ptIdx q ||| 2 ^ ptIdx r := by
  apply Nat.eq_of_testBit_eq; intro n; rw [Bool.eq_iff_iff, testBit_maskOf]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto

private def allTransTriples : List ℕ :=
  (List.finRange 6).flatMap fun i ↦ (List.finRange 6).flatMap fun j ↦
    (List.finRange 6).flatMap fun k ↦ if i < j ∧ j < k then
      ([0, 1] : List (Fin 2)).flatMap fun bi ↦ ([0, 1] : List (Fin 2)).flatMap fun bj ↦
        ([0, 1] : List (Fin 2)).map fun bk ↦
          2 ^ ptIdx (i, bi) ||| 2 ^ ptIdx (j, bj) ||| 2 ^ ptIdx (k, bk)
    else []

private lemma fin6_sorted_three (I : Finset (Fin 6)) (hI : #I = 3) :
    ∃ i j k : Fin 6, i < j ∧ j < k ∧ I = {i, j, k} := by revert I hI; decide

private lemma maskOf_mem_allTransTriples {T : Finset Pt} (h3 : #T = 3)
    (htr : ∀ i : Fin 6, ¬ ((i, 0) ∈ T ∧ (i, 1) ∈ T)) : maskOf T ∈ allTransTriples := by
  have hinj : Set.InjOn Prod.fst (T : Set Pt) := fun ⟨i, bp⟩ hp ⟨j, bq⟩ hq hpq ↦ by
    dsimp at hpq; subst hpq; fin_cases bp <;> fin_cases bq
    · rfl
    · exact False.elim (htr i ⟨hp, hq⟩)
    · exact False.elim (htr i ⟨hq, hp⟩)
    · rfl
  obtain ⟨i, j, k, hij, hjk, hI⟩ :=
    fin6_sorted_three (T.image Prod.fst) ((card_image_of_injOn hinj).trans h3)
  obtain ⟨⟨i', bi⟩, hpi, rfl⟩ := mem_image.mp (hI ▸ mem_insert_self i {j, k})
  obtain ⟨⟨j', bj⟩, hpj, rfl⟩ := mem_image.mp (hI ▸ mem_insert_of_mem (mem_insert_self j {k}))
  obtain ⟨⟨k', bk⟩, hpk, rfl⟩ :=
    mem_image.mp (hI ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self k)))
  have hsub : ({(i', bi), (j', bj), (k', bk)} : Finset Pt) ⊆ T :=
    insert_subset hpi (insert_subset hpj (singleton_subset_iff.mpr hpk))
  have hc3 : #({(i', bi), (j', bj), (k', bk)} : Finset Pt) = 3 := by
    rw [card_insert_of_notMem, card_pair (fun h ↦ hjk.ne (congrArg Prod.fst h))]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hij.ne (congrArg Prod.fst h), fun h ↦ (hij.trans hjk).ne (congrArg Prod.fst h)⟩
  rw [← eq_of_subset_of_card_le hsub (by omega), maskOf_triple_eq]
  simp only [allTransTriples, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨i', j', k', ?_⟩; simp only [hij, hjk, and_self, ↓reduceIte]
  fin_cases bi <;> fin_cases bj <;> fin_cases bk <;> simp

private def compatMask (m c : ℕ) : Bool := let x := m &&& c; (x &&& (x - 1)) == 0

private lemma two_pow_land_pred_eq_zero (k : Fin 12) : (2 ^ k.1) &&& (2 ^ k.1 - 1) = 0 := by
  revert k; decide

private lemma maskOf_disjoint {T₁ T₂ : Finset Pt} (hd : Disjoint T₁ T₂) :
    maskOf T₁ &&& maskOf T₂ = 0 := by
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.zero_testBit, Bool.eq_false_iff]; intro h
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskOf, testBit_maskOf] at h
  rcases h with ⟨⟨p, hp₁, rfl⟩, ⟨q, hp₂, hqp⟩⟩
  exact disjoint_left.mp hd hp₁ (ptIdx_inj hqp ▸ hp₂)

private lemma compatMask_of_inter_le_one {T₁ T₂ : Finset Pt} (hle : #(T₁ ∩ T₂) ≤ 1) :
    compatMask (maskOf T₁) (maskOf T₂) = true := by
  dsimp [compatMask]; rw [beq_iff_eq]
  rcases eq_empty_or_nonempty (T₁ ∩ T₂) with hemp | ⟨p₀, hp₀⟩
  · rw [maskOf_disjoint (disjoint_iff_inter_eq_empty.mpr hemp)]; rfl
  · have hsing : T₁ ∩ T₂ = {p₀} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp₀) (by simpa using hle)).symm
    have hx : maskOf T₁ &&& maskOf T₂ = 2 ^ ptIdx p₀ := by
      apply Nat.eq_of_testBit_eq; intro n; rw [Bool.eq_iff_iff]
      simp only [Nat.testBit_and, Bool.and_eq_true, testBit_maskOf, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨p, hp₁, rfl⟩, ⟨q, hp₂, hqp⟩⟩
        exact congrArg ptIdx
          (mem_singleton.mp (hsing ▸ mem_inter.mpr ⟨hp₁, ptIdx_inj hqp ▸ hp₂⟩)).symm
      · intro hn; subst hn; exact ⟨⟨p₀, (mem_inter.mp hp₀).1, rfl⟩, ⟨p₀, (mem_inter.mp hp₀).2, rfl⟩⟩
    rw [hx]; exact two_pow_land_pred_eq_zero ⟨ptIdx p₀, ptIdx_lt p₀⟩

private def firstUnset (u : ℕ) : ℕ :=
  ((List.finRange 12).find? fun b ↦ !u.testBit b.1).map Fin.val |>.getD 12

private def checkClasses : List ℕ → List ℕ → Bool
  | [], _ => true
  | u0 :: rest, pool =>
    let cands := pool.filter fun m ↦ (m &&& u0) == 0
    cands.any fun m1 ↦ m1.testBit 1 &&
      let u1 := u0 ||| m1; let b2 := firstUnset u1
      cands.any fun m2 ↦ m2.testBit b2 && ((m2 &&& u1) == 0) &&
        let m3 := 4095 ^^^ (u1 ||| m2)
        cands.contains m3 && checkClasses rest
          (pool.filter fun m ↦ compatMask m m1 && compatMask m m2 && compatMask m m3)

private def checkSeed (seed : List ℕ) : Bool :=
  checkClasses seed (allTransTriples.filter fun m ↦ !m.testBit 0 && seed.all (compatMask m))

private lemma checkClasses_complete (pairs : List (Finset (Finset Pt) × Finset Pt)) (pool : List ℕ)
    (hcls : ∀ x ∈ pairs, #x.1 = 4 ∧
      (∀ T ∈ x.1, #T = 3 ∧ ∀ i : Fin 6, ¬ ((i, 0) ∈ T ∧ (i, 1) ∈ T)) ∧
      (∀ p : Pt, ∃ T ∈ x.1, p ∈ T) ∧
      (∀ T₁ ∈ x.1, ∀ T₂ ∈ x.1, T₁ ≠ T₂ → Disjoint T₁ T₂) ∧ x.2 ∈ x.1 ∧ (0, 0) ∈ x.2)
    (hpair : pairs.Pairwise fun x y ↦ ∀ T₁ ∈ x.1, ∀ T₂ ∈ y.1, #(T₁ ∩ T₂) ≤ 1)
    (hpool : ∀ x ∈ pairs, ∀ T ∈ x.1, T ≠ x.2 → maskOf T ∈ pool) :
    checkClasses (pairs.map fun x ↦ maskOf x.2) pool = true := by
  induction pairs generalizing pool with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨Q, S₀⟩
    obtain ⟨hQ4, hQtr, hQcov, hQdisj, hS₀Q, h00⟩ := hcls (Q, S₀) List.mem_cons_self
    obtain ⟨hpair_hd, hpair_tl⟩ := List.pairwise_cons.mp hpair
    rw [List.map_cons, checkClasses]
    let cands := pool.filter fun m ↦ (m &&& maskOf S₀) == 0
    have hcands_mem {T : Finset Pt} (hTQ : T ∈ Q) (hTne : T ≠ S₀) : maskOf T ∈ cands :=
      List.mem_filter.mpr ⟨hpool (Q, S₀) List.mem_cons_self T hTQ hTne,
        beq_iff_eq.mpr (maskOf_disjoint (hQdisj T hTQ S₀ hS₀Q hTne))⟩
    obtain ⟨T₁, hT₁Q, h01⟩ := hQcov (0, 1)
    have hT₁S₀ : T₁ ≠ S₀ := fun heq ↦ (hQtr S₀ hS₀Q).2 0 ⟨h00, heq ▸ h01⟩
    have hm1_bit : (maskOf T₁).testBit 1 = true := (testBit_maskOf_ptIdx T₁ (0, 1)).mpr h01
    let u1 := maskOf S₀ ||| maskOf T₁
    have hex_unset : ∃ b ∈ List.finRange 12, (!u1.testBit b.1) = true := by
      have hcard6 : #(S₀ ∪ T₁) < #(univ : Finset Pt) := by
        rw [card_union_of_disjoint (hQdisj T₁ hT₁Q S₀ hS₀Q hT₁S₀).symm,
          (hQtr S₀ hS₀Q).1, (hQtr T₁ hT₁Q).1]; decide
      obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card hcard6
      refine ⟨⟨ptIdx q, ptIdx_lt q⟩, List.mem_finRange _, ?_⟩
      simp only [u1, Nat.testBit_or, Bool.not_eq_true', Bool.or_eq_false_iff]
      exact ⟨Bool.eq_false_iff.mpr fun h ↦ hq (mem_union_left _ ((testBit_maskOf_ptIdx S₀ q).mp h)),
        Bool.eq_false_iff.mpr fun h ↦ hq (mem_union_right _ ((testBit_maskOf_ptIdx T₁ q).mp h))⟩
    obtain ⟨b, hb_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_unset)
    have hb_unset : u1.testBit b.1 = false := by simpa using List.find?_some hb_find
    have hb2_eq : firstUnset u1 = b.1 := by simp [firstUnset, hb_find]
    let p₂ : Pt := (⟨b.1 / 2, by omega⟩, ⟨b.1 % 2, by omega⟩)
    have hp₂_idx : ptIdx p₂ = b.1 := by dsimp [p₂, ptIdx]; omega
    have hp₂_not : p₂ ∉ S₀ ∧ p₂ ∉ T₁ := by
      rw [← hp₂_idx, Nat.testBit_or, Bool.or_eq_false_iff] at hb_unset
      exact ⟨fun h ↦ by simp [(testBit_maskOf_ptIdx S₀ p₂).mpr h] at hb_unset,
        fun h ↦ by simp [(testBit_maskOf_ptIdx T₁ p₂).mpr h] at hb_unset⟩
    obtain ⟨T₂, hT₂Q, hp₂T₂⟩ := hQcov p₂
    have hT₂S₀ : T₂ ≠ S₀ := fun heq ↦ hp₂_not.1 (heq ▸ hp₂T₂)
    have hT₂T₁ : T₂ ≠ T₁ := fun heq ↦ hp₂_not.2 (heq ▸ hp₂T₂)
    have hm2_u1 : maskOf T₂ &&& u1 = 0 := by
      have hd0 := maskOf_disjoint (hQdisj T₂ hT₂Q S₀ hS₀Q hT₂S₀)
      have hd1 := maskOf_disjoint (hQdisj T₂ hT₂Q T₁ hT₁Q hT₂T₁)
      apply Nat.eq_of_testBit_eq; intro n
      have h0n := congrArg (·.testBit n) hd0; have h1n := congrArg (·.testBit n) hd1
      simp only [u1, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h0n h1n ⊢
      rw [Bool.and_or_distrib_left, h0n, h1n]; rfl
    have hsub3 : ({S₀, T₁, T₂} : Finset (Finset Pt)) ⊆ Q :=
      insert_subset hS₀Q (insert_subset hT₁Q (singleton_subset_iff.mpr hT₂Q))
    have hc3 : #({S₀, T₁, T₂} : Finset (Finset Pt)) = 3 := by
      rw [card_insert_of_notMem (by simp [hT₁S₀.symm, hT₂S₀.symm]), card_pair hT₂T₁.symm]
    obtain ⟨T₃, hT₃sd⟩ := card_pos.mp
      (by rw [card_sdiff_of_subset hsub3, hQ4, hc3]; decide : 0 < #(Q \ {S₀, T₁, T₂}))
    obtain ⟨hT₃Q, hT₃not⟩ := mem_sdiff.mp hT₃sd
    simp only [mem_insert, mem_singleton, not_or] at hT₃not
    have hQ_eq : Q = {T₃, S₀, T₁, T₂} :=
      (eq_of_subset_of_card_le (insert_subset hT₃Q hsub3) (by
        rw [card_insert_of_notMem (by simp [hT₃not.1, hT₃not.2.1, hT₃not.2.2]), hc3, hQ4])).symm
    have h4095_lt (k : Fin 12) : (4095 : ℕ).testBit k.1 = decide (k.1 < 12) := by revert k; decide
    have hm3_eq : 4095 ^^^ (u1 ||| maskOf T₂) = maskOf T₃ := by
      apply Nat.eq_of_testBit_eq; intro n
      have h4095 : (4095 : ℕ).testBit n = decide (n < 12) := by
        rcases lt_or_ge n 12 with hn | hn
        · exact h4095_lt ⟨n, hn⟩
        · rw [decide_eq_false (by omega)]
          exact Nat.testBit_lt_two_pow
            ((by decide : 4095 < 2 ^ 12).trans_le (Nat.pow_le_pow_right (by decide) hn))
      have hor : ((u1 ||| maskOf T₂) ||| maskOf T₃).testBit n = (4095 : ℕ).testBit n := by
        rw [h4095, Bool.eq_iff_iff]
        simp only [u1, Nat.testBit_or, Bool.or_eq_true, testBit_maskOf, decide_eq_true_eq]
        refine ⟨?_, fun hn ↦ ?_⟩
        · rintro (((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) <;> exact ptIdx_lt p
        · let p : Pt := (⟨n / 2, by omega⟩, ⟨n % 2, by omega⟩)
          have hp : ptIdx p = n := by dsimp [p, ptIdx]; omega
          obtain ⟨T, hTQ, hpT⟩ := hQcov p
          rw [hQ_eq] at hTQ; simp only [mem_insert, mem_singleton] at hTQ
          rcases hTQ with rfl | rfl | rfl | rfl
          · exact Or.inr ⟨p, hpT, hp⟩
          · exact Or.inl (Or.inl (Or.inl ⟨p, hpT, hp⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨p, hpT, hp⟩))
          · exact Or.inl (Or.inr ⟨p, hpT, hp⟩)
      have hand : ((u1 ||| maskOf T₂) &&& maskOf T₃).testBit n = false := by
        have hd0 := congrArg (·.testBit n)
          (maskOf_disjoint (hQdisj S₀ hS₀Q T₃ hT₃Q (Ne.symm hT₃not.1)))
        have hd1 := congrArg (·.testBit n)
          (maskOf_disjoint (hQdisj T₁ hT₁Q T₃ hT₃Q (Ne.symm hT₃not.2.1)))
        have hd2 := congrArg (·.testBit n)
          (maskOf_disjoint (hQdisj T₂ hT₂Q T₃ hT₃Q (Ne.symm hT₃not.2.2)))
        simp only [u1, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hd0 hd1 hd2 ⊢
        revert hd0 hd1 hd2
        cases (maskOf S₀).testBit n <;> cases (maskOf T₁).testBit n <;>
          cases (maskOf T₂).testBit n <;> cases (maskOf T₃).testBit n <;> decide
      rw [Nat.testBit_xor, ← hor, Nat.testBit_or]; rw [Nat.testBit_and] at hand
      revert hand; cases (u1 ||| maskOf T₂).testBit n <;> cases (maskOf T₃).testBit n <;> decide
    refine List.any_eq_true.mpr ⟨maskOf T₁, hcands_mem hT₁Q hT₁S₀, ?_⟩
    dsimp only; rw [hm1_bit, Bool.true_and]
    refine List.any_eq_true.mpr ⟨maskOf T₂, hcands_mem hT₂Q hT₂S₀, ?_⟩
    have hm2_bit : (maskOf T₂).testBit (firstUnset u1) = true :=
      hb2_eq.symm ▸ hp₂_idx ▸ (testBit_maskOf_ptIdx T₂ p₂).mpr hp₂T₂
    have hm3_cands : cands.contains (4095 ^^^ (u1 ||| maskOf T₂)) = true :=
      hm3_eq.symm ▸ List.contains_iff_mem.mpr (hcands_mem hT₃Q hT₃not.1)
    rw [hm2_bit, beq_iff_eq.mpr hm2_u1, hm3_cands, Bool.true_and, Bool.true_and, Bool.true_and]
    refine ih _ (fun x hx ↦ hcls x (List.mem_cons_of_mem _ hx)) hpair_tl fun x hx T hTx hTne ↦ ?_
    refine List.mem_filter.mpr ⟨hpool x (List.mem_cons_of_mem _ hx) T hTx hTne, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨compatMask_of_inter_le_one (by rw [inter_comm]; exact hpair_hd x hx T₁ hT₁Q T hTx),
      compatMask_of_inter_le_one (by rw [inter_comm]; exact hpair_hd x hx T₂ hT₂Q T hTx)⟩,
      hm3_eq.symm ▸
        compatMask_of_inter_le_one (by rw [inter_comm]; exact hpair_hd x hx T₃ hT₃Q T hTx)⟩

private def Exts (S : Fin 5 → Finset Pt) : Prop :=
  ∃ P, IsFiveClasses P ∧ ∀ j : Fin 5, S j ∈ P j ∧ (0, 0) ∈ S j

private lemma checkSeed_eq_true_of_exts {S : Fin 5 → Finset Pt} (h : Exts S) :
    checkSeed ((List.finRange 5).map fun j ↦ maskOf (S j)) = true := by
  obtain ⟨P, hP, hS⟩ := h
  let pairs := (List.finRange 5).map fun j ↦ (P j, S j)
  have hmap : ((List.finRange 5).map fun j ↦ maskOf (S j)) = pairs.map fun x ↦ maskOf x.2 := by
    simp [pairs, List.map_map]
  rw [checkSeed, hmap]; refine checkClasses_complete pairs _ ?_ ?_ ?_
  · intro x hx; rcases List.mem_map.mp hx with ⟨j, -, rfl⟩
    exact ⟨hP.card_class j, fun T hT ↦ ⟨hP.card_triple hT, hP.transverse hT⟩,
      hP.covers j, fun T₁ h₁ T₂ h₂ hne ↦ hP.disjoint_in_class h₁ h₂ hne, hS j⟩
  · rw [List.pairwise_map]
    exact (List.nodup_finRange 5).pairwise_of_forall_ne fun _ _ _ _ hne _ h₁ _ h₂ ↦
      hP.inter_le_one h₁ h₂ hne
  · intro x hx T hT hTne; rcases List.mem_map.mp hx with ⟨j, -, rfl⟩
    refine List.mem_filter.mpr
      ⟨maskOf_mem_allTransTriples (hP.card_triple hT) (hP.transverse hT), ?_⟩
    simp only [Bool.and_eq_true]; refine ⟨?_, List.all_eq_true.mpr fun m hm ↦ ?_⟩
    · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h0
      exact disjoint_left.mp (hP.disjoint_in_class hT (hS j).1 hTne)
        ((testBit_maskOf_ptIdx T (0, 0)).mp h0) (hS j).2
    · rw [← hmap] at hm; rcases List.mem_map.mp hm with ⟨j', -, rfl⟩
      rcases eq_or_ne j j' with rfl | hne
      · have hd := disjoint_iff_inter_eq_empty.mp (hP.disjoint_in_class hT (hS j).1 hTne)
        exact compatMask_of_inter_le_one (by rw [hd]; simp)
      · exact compatMask_of_inter_le_one (hP.inter_le_one hT (hS j').1 hne)

private def maskLit (i : Fin 6) (bi : Fin 2) (j : Fin 6) (bj : Fin 2) : ℕ :=
  2 ^ ptIdx (0, 0) ||| 2 ^ ptIdx (i, bi) ||| 2 ^ ptIdx (j, bj)

private def seedListA : List ℕ :=
  [maskLit 1 0 2 0, maskLit 2 1 3 0, maskLit 3 1 4 0, maskLit 4 1 5 0, maskLit 5 1 1 1]

private def seedListB : List ℕ :=
  [maskLit 1 0 2 0, maskLit 2 1 3 0, maskLit 3 1 1 1, maskLit 4 0 5 0, maskLit 4 1 5 1]

private def seedListB' : List ℕ :=
  [maskLit 1 0 2 0, maskLit 2 1 1 1, maskLit 3 0 4 0, maskLit 4 1 5 0, maskLit 5 1 3 1]

private lemma checkSeed_seedListA : checkSeed seedListA = false := by decide

private lemma checkSeed_seedListB : checkSeed seedListB = false := by decide

private lemma checkSeed_seedListB' : checkSeed seedListB' = false := by decide

private def wreathPerm (σ : Equiv.Perm (Fin 6)) (ψ : Fin 6 → Equiv.Perm (Fin 2)) :
    Equiv.Perm Pt where
  toFun p := (σ p.1, ψ p.1 p.2)
  invFun p := (σ.symm p.1, (ψ (σ.symm p.1)).symm p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma exts_reindex {S : Fin 5 → Finset Pt} (h : Exts S) (π : Equiv.Perm (Fin 5)) :
    Exts (S ∘ π) := by
  obtain ⟨P, hP, hS⟩ := h
  exact ⟨P ∘ π, ⟨fun j ↦ hP.card_class (π j), fun hT ↦ hP.card_triple hT,
    fun hT ↦ hP.transverse hT, fun j ↦ hP.covers (π j), fun h₁ h₂ hne ↦
      hP.disjoint_in_class h₁ h₂ hne, fun h₁ h₂ hne ↦
      hP.inter_le_one h₁ h₂ (π.injective.ne hne)⟩, fun j ↦ hS (π j)⟩

private lemma exts_wreath {S : Fin 5 → Finset Pt} (h : Exts S) (σ : Equiv.Perm (Fin 6))
    (ψ : Fin 6 → Equiv.Perm (Fin 2)) (hσ0 : σ 0 = 0) (hψ0 : ψ 0 0 = 0) :
    Exts (fun j ↦ (wreathPerm σ ψ).finsetCongr (S j)) := by
  obtain ⟨P, hP, hS⟩ := h; let w := wreathPerm σ ψ
  have hw0 : w (0, 0) = (0, 0) := Prod.ext hσ0 hψ0
  refine ⟨fun j ↦ (P j).map w.finsetCongr.toEmbedding, ⟨fun j ↦ by simp [hP.card_class j],
    fun hT ↦ ?_, fun hT i ⟨hi0, hi1⟩ ↦ ?_, fun j p ↦ ?_, fun h₁ h₂ hne ↦ ?_,
    fun h₁ h₂ hne ↦ ?_⟩, fun j ↦ ⟨mem_map_of_mem _ (hS j).1,
      hw0 ▸ mem_map_of_mem w.toEmbedding (hS j).2⟩⟩
  · rcases mem_map.mp hT with ⟨T₀, hT₀, rfl⟩; simpa using hP.card_triple hT₀
  · rcases mem_map.mp hT with ⟨T₀, hT₀, rfl⟩
    have hm0 : (σ.symm i, (ψ (σ.symm i)).symm 0) ∈ T₀ :=
      by simpa [w, wreathPerm] using mem_map_of_mem w.symm.toEmbedding hi0
    have hm1 : (σ.symm i, (ψ (σ.symm i)).symm 1) ∈ T₀ :=
      by simpa [w, wreathPerm] using mem_map_of_mem w.symm.toEmbedding hi1
    have hne_b : (ψ (σ.symm i)).symm 0 ≠ (ψ (σ.symm i)).symm 1 :=
      (ψ (σ.symm i)).symm.injective.ne (by decide)
    rcases h0 : (ψ (σ.symm i)).symm 0 with ⟨v0, hv0⟩
    rcases h1 : (ψ (σ.symm i)).symm 1 with ⟨v1, hv1⟩
    rw [h0] at hm0 hne_b; rw [h1] at hm1 hne_b
    interval_cases v0 <;> interval_cases v1
    · exact absurd rfl hne_b
    · exact hP.transverse hT₀ (σ.symm i) ⟨hm0, hm1⟩
    · exact hP.transverse hT₀ (σ.symm i) ⟨hm1, hm0⟩
    · exact absurd rfl hne_b
  · obtain ⟨T₀, hT₀, hp₀⟩ := hP.covers j (w.symm p)
    exact ⟨w.finsetCongr T₀, mem_map_of_mem _ hT₀, by simpa using hp₀⟩
  · rcases mem_map.mp h₁ with ⟨A₁, hA₁, rfl⟩; rcases mem_map.mp h₂ with ⟨A₂, hA₂, rfl⟩
    have hd := hP.disjoint_in_class hA₁ hA₂ fun heq ↦ hne (by rw [heq])
    exact disjoint_left.mpr fun p hp₁ hp₂ ↦ disjoint_left.mp hd
      (by simpa using mem_map_of_mem w.symm.toEmbedding hp₁)
      (by simpa using mem_map_of_mem w.symm.toEmbedding hp₂)
  · rcases mem_map.mp h₁ with ⟨A₁, hA₁, rfl⟩; rcases mem_map.mp h₂ with ⟨A₂, hA₂, rfl⟩
    change #(A₁.map w.toEmbedding ∩ A₂.map w.toEmbedding) ≤ 1
    rw [← map_inter, card_map]; exact hP.inter_le_one hA₁ hA₂ hne

private lemma exts_disj {S : Fin 5 → Finset Pt} (h : Exts S) {j₁ j₂ : Fin 5} (hne : j₁ ≠ j₂)
    {p : Pt} (hp0 : p ≠ (0, 0)) (h₁ : p ∈ S j₁) (h₂ : p ∈ S j₂) : False := by
  obtain ⟨P, hP, hS⟩ := h
  have h2 : 2 ≤ #(S j₁ ∩ S j₂) := by
    simpa [card_pair hp0.symm] using card_le_card (subset_inter
      (insert_subset (hS j₁).2 (singleton_subset_iff.mpr h₁))
      (insert_subset (hS j₂).2 (singleton_subset_iff.mpr h₂)))
  have h1 := hP.inter_le_one (hS j₁).1 (hS j₂).1 hne; omega

private lemma exts_fst_ne_zero {S : Fin 5 → Finset Pt} (h : Exts S) {j : Fin 5} {p : Pt}
    (hp : p ∈ S j) (hp0 : p ≠ (0, 0)) : p.1 ≠ 0 := by
  obtain ⟨P, hP, hS⟩ := id h
  intro heq; rcases p with ⟨i, b⟩; dsimp at heq; subst heq; fin_cases b
  · exact hp0 rfl
  · exact hP.transverse (hS j).1 0 ⟨(hS j).2, hp⟩

private lemma exts_cover {S : Fin 5 → Finset Pt} (h : Exts S) {p : Pt} (hp : p.1 ≠ 0) :
    ∃ j : Fin 5, p ∈ S j := by
  obtain ⟨P, hP, hS⟩ := id h
  let U := (univ : Finset Pt).filter fun q ↦ q.1 ≠ 0
  let E := fun j : Fin 5 ↦ (S j).erase (0, 0)
  have hsub : (univ : Finset (Fin 5)).biUnion E ⊆ U := fun q hq ↦ by
    rcases mem_biUnion.mp hq with ⟨j, -, hqj⟩
    exact mem_filter.mpr ⟨mem_univ q,
      exts_fst_ne_zero h (mem_of_mem_erase hqj) (mem_erase.mp hqj).1⟩
  have hpd : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint E := fun j₁ _ j₂ _ hne ↦
    disjoint_left.mpr fun q hq₁ hq₂ ↦
      exts_disj h hne (mem_erase.mp hq₁).1 (mem_of_mem_erase hq₁) (mem_of_mem_erase hq₂)
  have hcE : #((univ : Finset (Fin 5)).biUnion E) = 10 := by
    rw [card_biUnion hpd, sum_const_nat fun j _ ↦ by
      rw [card_erase_of_mem (hS j).2, hP.card_triple (hS j).1]]; rfl
  have hcU : #U = 10 := by decide
  have heq : (univ : Finset (Fin 5)).biUnion E = U := eq_of_subset_of_card_le hsub (by omega)
  have hpU : p ∈ (univ : Finset (Fin 5)).biUnion E := by
    rw [heq]; exact mem_filter.mpr ⟨mem_univ p, hp⟩
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp hpU; exact ⟨j, mem_of_mem_erase hj⟩

private lemma exts_third {S : Fin 5 → Finset Pt} (h : Exts S) {j : Fin 5} {a : Fin 6} {α : Fin 2}
    (ha0 : a ≠ 0) (ha : (a, α) ∈ S j) :
    ∃ (b : Fin 6) (β : Fin 2), b ≠ 0 ∧ b ≠ a ∧ S j = {(0, 0), (a, α), (b, β)} := by
  obtain ⟨P, hP, hS⟩ := id h
  have ha00 : (a, α) ≠ (0, 0) := fun heq ↦ ha0 (congrArg Prod.fst heq)
  obtain ⟨⟨b, β⟩, hsing⟩ := card_eq_one.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ha00, ha⟩), card_erase_of_mem (hS j).2,
      hP.card_triple (hS j).1] : #(((S j).erase (0, 0)).erase (a, α)) = 1)
  obtain ⟨hba, hb_er⟩ := mem_erase.mp (hsing ▸ mem_singleton_self _)
  obtain ⟨hb00, hbS⟩ := mem_erase.mp hb_er
  refine ⟨b, β, exts_fst_ne_zero h hbS hb00, fun heq ↦ ?_, ?_⟩
  · subst heq; fin_cases α <;> fin_cases β
    · exact hba rfl
    · exact hP.transverse (hS j).1 b ⟨ha, hbS⟩
    · exact hP.transverse (hS j).1 b ⟨hbS, ha⟩
    · exact hba rfl
  · rw [← insert_erase (hS j).2, ← insert_erase (mem_erase.mpr ⟨ha00, ha⟩), hsing]

private lemma exts_norm_pt {S : Fin 5 → Finset Pt} (h : Exts S) (L : Finset (Fin 6)) (h0 : 0 ∈ L)
    {t b : Fin 6} (ht : t ∉ L) (hb : b ∉ L) (β : Fin 2) :
    ∃ S', Exts S' ∧ (∀ j, (∀ p ∈ S j, p.1 ∈ L) → S' j = S j) ∧
      (∀ j, ∀ p : Pt, p.1 ∈ L → (p ∈ S' j ↔ p ∈ S j)) ∧ ∀ j, (t, 0) ∈ S' j ↔ (b, β) ∈ S j := by
  let σ := Equiv.swap t b
  let ψ : Fin 6 → Equiv.Perm (Fin 2) := fun i ↦ if i = b ∧ β = 1 then Equiv.swap 0 1 else 1
  let w := wreathPerm σ ψ
  have hw_fix {p : Pt} (hp : p.1 ∈ L) : w p = p := by
    have hpt : p.1 ≠ t := fun heq ↦ ht (heq ▸ hp)
    have hpb : p.1 ≠ b := fun heq ↦ hb (heq ▸ hp)
    exact Prod.ext (Equiv.swap_apply_of_ne_of_ne hpt hpb) (by dsimp [w, wreathPerm, ψ]; simp [hpb])
  have hw_hit : w (b, β) = (t, 0) := by
    refine Prod.ext (Equiv.swap_apply_right t b) ?_
    rcases β with ⟨v, hv⟩; interval_cases v <;> dsimp [w, wreathPerm, ψ] <;> simp
  refine ⟨fun j ↦ w.finsetCongr (S j),
    exts_wreath h σ ψ (congrArg Prod.fst (hw_fix (p := (0, 0)) h0))
      (congrArg Prod.snd (hw_fix (p := (0, 0)) h0)),
    fun j hj ↦ ?_, fun j p hp ↦ ?_, fun j ↦ by rw [← hw_hit]; simp [Equiv.finsetCongr_apply]⟩
  · ext q; simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨r, hr, hqr⟩ ↦ by rw [← hqr, hw_fix (hj r hr)]; exact hr,
      fun hq ↦ ⟨q, hq, hw_fix (hj q hq)⟩⟩
  · conv_lhs => rw [← hw_fix hp]
    simp [Equiv.finsetCongr_apply]

private lemma exts_forced_last {S : Fin 5 → Finset Pt} (h : Exts S) {p₁ p₂ : Pt} (hp12 : p₁ ≠ p₂)
    (hrem : ∀ p : Pt, p.1 ≠ 0 → p ∉ S 0 → p ∉ S 1 → p ∉ S 2 → p ∉ S 3 → p = p₁ ∨ p = p₂) :
    p₁ ∈ S 4 ∧ p₂ ∈ S 4 ∧ S 4 = {(0, 0), p₁, p₂} := by
  obtain ⟨P, hP, hS⟩ := id h
  have hsub : (S 4).erase (0, 0) ⊆ {p₁, p₂} := fun p hp ↦ by
    obtain ⟨hp0, hp4⟩ := mem_erase.mp hp
    rcases hrem p (exts_fst_ne_zero h hp4 hp0)
      (fun h0 ↦ exts_disj h (by decide) hp0 hp4 h0) (fun h1 ↦ exts_disj h (by decide) hp0 hp4 h1)
      (fun h2 ↦ exts_disj h (by decide) hp0 hp4 h2)
      (fun h3 ↦ exts_disj h (by decide) hp0 hp4 h3) with rfl | rfl <;> simp
  have heq : (S 4).erase (0, 0) = {p₁, p₂} := eq_of_subset_of_card_le hsub
    (by rw [card_pair hp12, card_erase_of_mem (hS 4).2, hP.card_triple (hS 4).1])
  have hS4 : S 4 = {(0, 0), p₁, p₂} := by rw [← insert_erase (hS 4).2, heq]
  exact ⟨hS4 ▸ by simp, hS4 ▸ by simp, hS4⟩

private lemma exts_place_pt {S : Fin 5 → Finset Pt} (h : Exts S) {j₀ : Fin 5} {p : Pt}
    (hp0 : p.1 ≠ 0) (hnot : ∀ k : Fin 5, k < j₀ → p ∉ S k) :
    ∃ S', Exts S' ∧ (∀ k : Fin 5, k < j₀ → S' k = S k) ∧ p ∈ S' j₀ := by
  obtain ⟨j, hj⟩ := exts_cover h hp0
  refine ⟨S ∘ Equiv.swap j₀ j, exts_reindex h (Equiv.swap j₀ j), fun k hk ↦ ?_, ?_⟩
  · dsimp; rw [Equiv.swap_apply_of_ne_of_ne hk.ne (fun heq ↦ hnot k hk (heq ▸ hj))]
  · dsimp; rwa [Equiv.swap_apply_left]

private lemma exts_norm_third {S : Fin 5 → Finset Pt} (h : Exts S) (L : Finset (Fin 6))
    (h0 : 0 ∈ L) {j₀ : Fin 5} {a t b : Fin 6} {α β : Fin 2} (ha0 : a ≠ 0) (haL : a ∈ L)
    (ht : t ∉ L) (hb : b ∉ L) (hprev : ∀ k : Fin 5, k < j₀ → ∀ p ∈ S k, p.1 ∈ L)
    (hSj : S j₀ = {(0, 0), (a, α), (b, β)}) :
    ∃ S', Exts S' ∧ (∀ k : Fin 5, k < j₀ → S' k = S k) ∧ S' j₀ = {(0, 0), (a, α), (t, 0)} := by
  obtain ⟨S', hS', hfix, hmem, hhit⟩ := exts_norm_pt h L h0 ht hb β
  refine ⟨S', hS', fun k hk ↦ hfix k (hprev k hk), ?_⟩
  obtain ⟨P', hP', hS'P⟩ := id hS'
  have ht0 : t ≠ 0 := fun heq ↦ ht (heq ▸ h0); have hta : t ≠ a := fun heq ↦ ht (heq ▸ haL)
  have hsub : ({(0, 0), (a, α), (t, 0)} : Finset Pt) ⊆ S' j₀ :=
    insert_subset (hS'P j₀).2 (insert_subset ((hmem j₀ (a, α) haL).mpr (hSj ▸ by simp))
      (singleton_subset_iff.mpr ((hhit j₀).mpr (hSj ▸ by simp))))
  have hc3 : #({(0, 0), (a, α), (t, 0)} : Finset Pt) = 3 := by
    rw [card_insert_of_notMem, card_pair (fun h ↦ hta.symm (congrArg Prod.fst h))]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ ha0.symm (congrArg Prod.fst h), fun h ↦ ht0.symm (congrArg Prod.fst h)⟩
  exact (eq_of_subset_of_card_le hsub (by rw [hc3, hP'.card_triple (hS'P j₀).1])).symm

private lemma exts_norm_slot {S : Fin 5 → Finset Pt} (h : Exts S) (L : Finset (Fin 6))
    (h0 : 0 ∈ L) {j₀ : Fin 5} {t₁ t₂ : Fin 6} (ht₁ : t₁ ∉ L) (ht₂ : t₂ ∉ insert t₁ L)
    (hprev : ∀ k : Fin 5, k < j₀ → ∀ p ∈ S k, p.1 ∈ L)
    (hdisj_L : ∀ p ∈ S j₀, p ≠ (0, 0) → p.1 ∉ L) :
    ∃ S', Exts S' ∧ (∀ k : Fin 5, k < j₀ → S' k = S k) ∧ S' j₀ = {(0, 0), (t₁, 0), (t₂, 0)} := by
  obtain ⟨P, hP, hS⟩ := id h
  obtain ⟨⟨a, α⟩, ha_er⟩ := card_pos.mp (by
    rw [card_erase_of_mem (hS j₀).2, hP.card_triple (hS j₀).1]; decide :
      0 < #((S j₀).erase (0, 0)))
  obtain ⟨S₁, hS₁, hfix₁, hmem₁, hhit₁⟩ :=
    exts_norm_pt h L h0 ht₁ (hdisj_L (a, α) (mem_of_mem_erase ha_er) (mem_erase.mp ha_er).1) α
  have ht₁0 : t₁ ≠ 0 := fun heq ↦ ht₁ (heq ▸ h0)
  obtain ⟨b, β, hb0, hbt₁, hS₁_eq⟩ :=
    exts_third hS₁ ht₁0 ((hhit₁ j₀).mpr (mem_of_mem_erase ha_er))
  have hbL : b ∉ insert t₁ L := by
    simp only [mem_insert, not_or]; refine ⟨hbt₁, fun hb_in ↦ ?_⟩
    exact hdisj_L (b, β) ((hmem₁ j₀ (b, β) hb_in).mp (hS₁_eq ▸ by simp))
      (fun h00 ↦ hb0 (congrArg Prod.fst h00)) hb_in
  obtain ⟨S₂, hS₂, hfix₂, hS₂_eq⟩ := exts_norm_third hS₁ (insert t₁ L) (mem_insert_of_mem h0)
    ht₁0 (mem_insert_self t₁ L) ht₂ hbL
    (fun k hk p hp ↦ mem_insert_of_mem (hprev k hk p (hfix₁ k (hprev k hk) ▸ hp))) hS₁_eq
  exact ⟨S₂, hS₂, fun k hk ↦ (hfix₂ k hk).trans (hfix₁ k (hprev k hk)), hS₂_eq⟩

private lemma lt1_iff (k : Fin 5) : k < 1 ↔ k = 0 := by revert k; decide

private lemma lt2_iff (k : Fin 5) : k < 2 ↔ k = 0 ∨ k = 1 := by revert k; decide

private lemma lt3_iff (k : Fin 5) : k < 3 ↔ k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

private lemma finRange5_eq : List.finRange 5 = [0, 1, 2, 3, 4] := by decide

private lemma exts_bit_one {S : Fin 5 → Finset Pt} (h : Exts S) {j₀ k : Fin 5} (hne : j₀ ≠ k)
    (i : Fin 6) (δ : Fin 2) (hi0 : i ≠ 0) (hm0 : (i, 0) ∈ S k) (hmδ : (i, δ) ∈ S j₀) : δ = 1 := by
  rcases δ with ⟨v, hv⟩; interval_cases v
  · exact False.elim (exts_disj h hne (fun h0 ↦ hi0 (congrArg Prod.fst h0)) hmδ hm0)
  · rfl

private lemma exts_fiber_ne {S : Fin 5 → Finset Pt} (h : Exts S) {j₀ k₀ k₁ : Fin 5}
    (hne₀ : j₀ ≠ k₀) (hne₁ : j₀ ≠ k₁) (d i : Fin 6) (δ : Fin 2) (hi0 : i ≠ 0)
    (hm0 : (i, 0) ∈ S k₀) (hm1 : (i, 1) ∈ S k₁) (hmd : (d, δ) ∈ S j₀) : d ≠ i := fun heq ↦ by
  subst heq; have h1 := exts_bit_one h hne₀ d δ hi0 hm0 hmd; subst h1
  exact exts_disj h hne₁ (fun h0 ↦ hi0 (congrArg Prod.fst h0)) hmd hm1

private lemma exts_trans_contra {S : Fin 5 → Finset Pt} (h : Exts S)
    (hrem : ∀ p : Pt, p.1 ≠ 0 → p ∉ S 0 → p ∉ S 1 → p ∉ S 2 → p ∉ S 3 →
      p = (5, 0) ∨ p = (5, 1)) : False := by
  obtain ⟨hp0, hp1, -⟩ := exts_forced_last h (by decide) hrem
  obtain ⟨P, hP, hS⟩ := h; exact hP.transverse (hS 4).1 5 ⟨hp0, hp1⟩

private lemma exts_seed_contra {S : Fin 5 → Finset Pt} (h : Exts S)
    {p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 : Pt} (h0 : S 0 = {(0, 0), p0, q0})
    (h1 : S 1 = {(0, 0), p1, q1}) (h2 : S 2 = {(0, 0), p2, q2}) (h3 : S 3 = {(0, 0), p3, q3})
    (h4 : S 4 = {(0, 0), p4, q4})
    (hf : checkSeed [maskLit p0.1 p0.2 q0.1 q0.2, maskLit p1.1 p1.2 q1.1 q1.2,
      maskLit p2.1 p2.2 q2.1 q2.2, maskLit p3.1 p3.2 q3.1 q3.2,
      maskLit p4.1 p4.2 q4.1 q4.2] = false) : False := by
  have htrue := checkSeed_eq_true_of_exts h
  rw [finRange5_eq, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_nil, h0, h1, h2, h3, h4, maskOf_triple_eq, maskOf_triple_eq, maskOf_triple_eq,
    maskOf_triple_eq, maskOf_triple_eq] at htrue
  exact Bool.false_ne_true (hf.symm.trans htrue)

private lemma not_exts {S₀ : Fin 5 → Finset Pt} (h₀ : Exts S₀) : False := by
  obtain ⟨S₁, h₁, -, hS₁0⟩ := exts_norm_slot h₀ {0} (by decide) (j₀ := 0) (t₁ := 1) (t₂ := 2)
    (by decide) (by decide) (fun k hk ↦ absurd hk (by revert k; decide))
    fun p hp hp0 ↦ by simp [exts_fst_ne_zero h₀ hp hp0]
  obtain ⟨S₂, h₂, hfix₂, h21⟩ := exts_place_pt h₁ (j₀ := 1) (p := (2, 1)) (by decide)
    fun k hk ↦ by rw [(lt1_iff k).mp hk, hS₁0]; decide
  have hS₂0 := (hfix₂ 0 (by decide)).trans hS₁0
  obtain ⟨c, γ, hc0, hc2, hS₂1⟩ := exts_third h₂ (by decide) h21
  rcases eq_or_ne c 1 with rfl | hc1
  · obtain rfl := exts_bit_one h₂ (j₀ := 1) (k := 0) (by decide) 1 γ (by decide)
      (hS₂0 ▸ by simp) (hS₂1 ▸ by simp)
    obtain ⟨S₃, h₃, hfix₃, hS₃2⟩ := exts_norm_slot h₂ {0, 1, 2} (by decide) (j₀ := 2) (t₁ := 3)
      (t₂ := 4) (by decide) (by decide)
      (fun k hk ↦ by rcases (lt2_iff k).mp hk with rfl | rfl <;> [rw [hS₂0]; rw [hS₂1]] <;> decide)
      fun p hp hp0 hpL ↦ by
        have hp0' := exts_fst_ne_zero h₂ hp hp0
        have hor : p ∈ ({(0, 0), (1, 0), (2, 0)} : Finset Pt) ∨
            p ∈ ({(0, 0), (2, 1), (1, 1)} : Finset Pt) := by
          clear * - hp0' hpL; revert p hp0' hpL; decide
        rcases hor with hp_0 | hp_1
        · exact exts_disj h₂ (j₁ := 2) (j₂ := 0) (by decide) hp0 hp (hS₂0.symm ▸ hp_0)
        · exact exts_disj h₂ (j₁ := 2) (j₂ := 1) (by decide) hp0 hp (hS₂1.symm ▸ hp_1)
    have hS₃0 := (hfix₃ 0 (by decide)).trans hS₂0; have hS₃1 := (hfix₃ 1 (by decide)).trans hS₂1
    obtain ⟨S₄, h₄, hfix₄, h41⟩ := exts_place_pt h₃ (j₀ := 3) (p := (4, 1)) (by decide)
      fun k hk ↦ by
        rcases (lt3_iff k).mp hk with rfl | rfl | rfl <;> [rw [hS₃0]; rw [hS₃1]; rw [hS₃2]] <;>
          decide
    have hS₄0 := (hfix₄ 0 (by decide)).trans hS₃0; have hS₄1 := (hfix₄ 1 (by decide)).trans hS₃1
    have hS₄2 := (hfix₄ 2 (by decide)).trans hS₃2
    obtain ⟨d, δ, hd0, hd4, hS₄3⟩ := exts_third h₄ (by decide) h41
    have hd1 := exts_fiber_ne h₄ (j₀ := 3) (k₀ := 0) (k₁ := 1) (by decide) (by decide) d 1 δ
      (by decide) (hS₄0 ▸ by simp) (hS₄1 ▸ by simp) (hS₄3 ▸ by simp)
    have hd2 := exts_fiber_ne h₄ (j₀ := 3) (k₀ := 0) (k₁ := 1) (by decide) (by decide) d 2 δ
      (by decide) (hS₄0 ▸ by simp) (hS₄1 ▸ by simp) (hS₄3 ▸ by simp)
    have hd_not : d ∉ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := fun hd_in ↦ by
      obtain rfl : d = 3 := by
        clear * - hd_in hd0 hd1 hd2 hd4; revert d hd_in hd0 hd1 hd2 hd4; decide
      obtain rfl := exts_bit_one h₄ (j₀ := 3) (k := 2) (by decide) 3 δ (by decide)
        (hS₄2 ▸ by simp) (hS₄3 ▸ by simp)
      refine exts_trans_contra h₄ ?_
      rw [hS₄0, hS₄1, hS₄2, hS₄3]; simp only [mem_insert, mem_singleton]; decide
    obtain ⟨S₅, h₅, hfix₅, hS₅3⟩ := exts_norm_third h₄ {0, 1, 2, 3, 4} (by decide) (by decide)
      (by decide) (t := 5) (by decide) hd_not (fun k hk ↦ by
        rcases (lt3_iff k).mp hk with rfl | rfl | rfl <;> [rw [hS₄0]; rw [hS₄1]; rw [hS₄2]] <;>
          decide) hS₄3
    have hS₅0 := (hfix₅ 0 (by decide)).trans hS₄0; have hS₅1 := (hfix₅ 1 (by decide)).trans hS₄1
    have hS₅2 := (hfix₅ 2 (by decide)).trans hS₄2
    obtain ⟨-, -, hS₅4⟩ := exts_forced_last h₅ (p₁ := (5, 1)) (p₂ := (3, 1)) (by decide)
      (by rw [hS₅0, hS₅1, hS₅2, hS₅3]; simp only [mem_insert, mem_singleton]; decide)
    exact exts_seed_contra h₅ hS₅0 hS₅1 hS₅2 hS₅3 hS₅4 checkSeed_seedListB'
  · obtain ⟨S₃, h₃, hfix₃, hS₃1⟩ := exts_norm_third h₂ {0, 1, 2} (by decide) (by decide)
      (by decide) (t := 3) (by decide) (by simp [hc0, hc1, hc2])
      (fun k hk ↦ by rw [(lt1_iff k).mp hk, hS₂0]; decide) hS₂1
    have hS₃0 := (hfix₃ 0 (by decide)).trans hS₂0
    obtain ⟨S₄, h₄, hfix₄, h31⟩ := exts_place_pt h₃ (j₀ := 2) (p := (3, 1)) (by decide)
      fun k hk ↦ by rcases (lt2_iff k).mp hk with rfl | rfl <;> [rw [hS₃0]; rw [hS₃1]] <;> decide
    have hS₄0 := (hfix₄ 0 (by decide)).trans hS₃0; have hS₄1 := (hfix₄ 1 (by decide)).trans hS₃1
    obtain ⟨d, δ, hd0, hd3, hS₄2⟩ := exts_third h₄ (by decide) h31
    have hd2 := exts_fiber_ne h₄ (j₀ := 2) (k₀ := 0) (k₁ := 1) (by decide) (by decide) d 2 δ
      (by decide) (hS₄0 ▸ by simp) (hS₄1 ▸ by simp) (hS₄2 ▸ by simp)
    rcases eq_or_ne d 1 with rfl | hd1
    · obtain rfl := exts_bit_one h₄ (j₀ := 2) (k := 0) (by decide) 1 δ (by decide)
        (hS₄0 ▸ by simp) (hS₄2 ▸ by simp)
      obtain ⟨S₅, h₅, hfix₅, hS₅3⟩ := exts_norm_slot h₄ {0, 1, 2, 3} (by decide) (j₀ := 3)
        (t₁ := 4) (t₂ := 5) (by decide) (by decide) (fun k hk ↦ by
          rcases (lt3_iff k).mp hk with rfl | rfl | rfl <;> [rw [hS₄0]; rw [hS₄1]; rw [hS₄2]] <;>
            decide)
        fun p hp hp0 hpL ↦ by
          have hp0' := exts_fst_ne_zero h₄ hp hp0
          have hor : p ∈ ({(0, 0), (1, 0), (2, 0)} : Finset Pt) ∨
              p ∈ ({(0, 0), (2, 1), (3, 0)} : Finset Pt) ∨
              p ∈ ({(0, 0), (3, 1), (1, 1)} : Finset Pt) := by
            clear * - hp0' hpL; revert p hp0' hpL; decide
          rcases hor with hp_0 | hp_1 | hp_2
          · exact exts_disj h₄ (j₁ := 3) (j₂ := 0) (by decide) hp0 hp (hS₄0.symm ▸ hp_0)
          · exact exts_disj h₄ (j₁ := 3) (j₂ := 1) (by decide) hp0 hp (hS₄1.symm ▸ hp_1)
          · exact exts_disj h₄ (j₁ := 3) (j₂ := 2) (by decide) hp0 hp (hS₄2.symm ▸ hp_2)
      have hS₅0 := (hfix₅ 0 (by decide)).trans hS₄0; have hS₅1 := (hfix₅ 1 (by decide)).trans hS₄1
      have hS₅2 := (hfix₅ 2 (by decide)).trans hS₄2
      obtain ⟨-, -, hS₅4⟩ := exts_forced_last h₅ (p₁ := (4, 1)) (p₂ := (5, 1)) (by decide)
        (by rw [hS₅0, hS₅1, hS₅2, hS₅3]; simp only [mem_insert, mem_singleton]; decide)
      exact exts_seed_contra h₅ hS₅0 hS₅1 hS₅2 hS₅3 hS₅4 checkSeed_seedListB
    · obtain ⟨S₅, h₅, hfix₅, hS₅2⟩ := exts_norm_third h₄ {0, 1, 2, 3} (by decide) (by decide)
        (by decide) (t := 4) (by decide) (by simp [hd0, hd1, hd2, hd3]) (fun k hk ↦ by
          rcases (lt2_iff k).mp hk with rfl | rfl <;> [rw [hS₄0]; rw [hS₄1]] <;> decide) hS₄2
      have hS₅0 := (hfix₅ 0 (by decide)).trans hS₄0; have hS₅1 := (hfix₅ 1 (by decide)).trans hS₄1
      obtain ⟨S₆, h₆, hfix₆, h41⟩ := exts_place_pt h₅ (j₀ := 3) (p := (4, 1)) (by decide)
        fun k hk ↦ by
          rcases (lt3_iff k).mp hk with rfl | rfl | rfl <;> [rw [hS₅0]; rw [hS₅1]; rw [hS₅2]] <;>
            decide
      have hS₆0 := (hfix₆ 0 (by decide)).trans hS₅0; have hS₆1 := (hfix₆ 1 (by decide)).trans hS₅1
      have hS₆2 := (hfix₆ 2 (by decide)).trans hS₅2
      obtain ⟨e, ε, he0, he4, hS₆3⟩ := exts_third h₆ (by decide) h41
      have he2 := exts_fiber_ne h₆ (j₀ := 3) (k₀ := 0) (k₁ := 1) (by decide) (by decide) e 2 ε
        (by decide) (hS₆0 ▸ by simp) (hS₆1 ▸ by simp) (hS₆3 ▸ by simp)
      have he3 := exts_fiber_ne h₆ (j₀ := 3) (k₀ := 1) (k₁ := 2) (by decide) (by decide) e 3 ε
        (by decide) (hS₆1 ▸ by simp) (hS₆2 ▸ by simp) (hS₆3 ▸ by simp)
      have he_not : e ∉ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := fun he_in ↦ by
        obtain rfl : e = 1 := by
          clear * - he_in he0 he2 he3 he4; revert e he_in he0 he2 he3 he4; decide
        obtain rfl := exts_bit_one h₆ (j₀ := 3) (k := 0) (by decide) 1 ε (by decide)
          (hS₆0 ▸ by simp) (hS₆3 ▸ by simp)
        refine exts_trans_contra h₆ ?_
        rw [hS₆0, hS₆1, hS₆2, hS₆3]; simp only [mem_insert, mem_singleton]; decide
      obtain ⟨S₇, h₇, hfix₇, hS₇3⟩ := exts_norm_third h₆ {0, 1, 2, 3, 4} (by decide) (by decide)
        (by decide) (t := 5) (by decide) he_not (fun k hk ↦ by
          rcases (lt3_iff k).mp hk with rfl | rfl | rfl <;> [rw [hS₆0]; rw [hS₆1]; rw [hS₆2]] <;>
            decide) hS₆3
      have hS₇0 := (hfix₇ 0 (by decide)).trans hS₆0; have hS₇1 := (hfix₇ 1 (by decide)).trans hS₆1
      have hS₇2 := (hfix₇ 2 (by decide)).trans hS₆2
      obtain ⟨-, -, hS₇4⟩ := exts_forced_last h₇ (p₁ := (5, 1)) (p₂ := (1, 1)) (by decide)
        (by rw [hS₇0, hS₇1, hS₇2, hS₇3]; simp only [mem_insert, mem_singleton]; decide)
      exact exts_seed_contra h₇ hS₇0 hS₇1 hS₇2 hS₇3 hS₇4 checkSeed_seedListA

/-- Nonexistence of a uniform $4$-GDD of exponential type $2^6 5^1$. -/
public theorem not_exists_isUniformSetGDD_four_six_five {X : Type*} :
    ¬ ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne 6 5 groups := by
  classical
  rintro ⟨groups, blocks, h, ht⟩
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  obtain ⟨hp, hcap, hpair⟩ := isSetGDD_iff_forall_pair.mp h.1
  obtain ⟨G₀, hG₀, hm5, htwo6⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  let eG₀ : Fin 5 ≃ G₀ := (Fintype.equivFinOfCardEq (by simp [hm5])).symm
  let x₀ (j : Fin 5) : X := (eG₀ j).1
  have hx₀_inj : Function.Injective x₀ := fun _ _ hxy ↦ eG₀.injective (Subtype.ext hxy)
  let eGrps : Fin 6 ≃ (groups.erase G₀) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans htwo6.1)).symm
  let H (i : Fin 6) : Finset X := (eGrps i).1
  have hH_er (i : Fin 6) : H i ∈ groups.erase G₀ := (eGrps i).2
  have hH_mem (i : Fin 6) : H i ∈ groups := mem_of_mem_erase (hH_er i)
  have hH_ne (i : Fin 6) : H i ≠ G₀ := (mem_erase.mp (hH_er i)).1
  let eH (i : Fin 6) : Fin 2 ≃ H i :=
    (Fintype.equivFinOfCardEq (by simp [htwo6.2 (H i) (hH_er i)])).symm
  let x₁ (p : Pt) : X := (eH p.1 p.2).1
  have hx₁_mem (p : Pt) : x₁ p ∈ H p.1 := (eH p.1 p.2).2
  have hx₁_not_G₀ (p : Pt) : x₁ p ∉ G₀ := fun hm ↦
    hH_ne p.1 (hp.eq_of_mem (hH_mem p.1) hG₀ (hx₁_mem p) hm)
  have hx₁_inj : Function.Injective x₁ := fun p q hpq ↦ by
    have hi : p.1 = q.1 := eGrps.injective (Subtype.ext
      (hp.eq_of_mem (hH_mem p.1) (hH_mem q.1) (hx₁_mem p) (hpq ▸ hx₁_mem q)))
    rcases p with ⟨i, bp⟩; rcases q with ⟨i', bq⟩; dsimp at hi; subst hi
    exact Prod.ext rfl ((eH i).injective (Subtype.ext hpq))
  have hx₁_surj {x : X} (hx : x ∉ G₀) : ∃ p : Pt, x₁ p = x := by
    obtain ⟨G, hG, hxG⟩ := hp.2.2 x
    have hGer : G ∈ groups.erase G₀ := mem_erase.mpr ⟨fun heq ↦ hx (heq ▸ hxG), hG⟩
    let i := eGrps.symm ⟨G, hGer⟩
    have hHi : H i = G := congrArg Subtype.val (eGrps.apply_symm_apply ⟨G, hGer⟩)
    exact ⟨(i, (eH i).symm ⟨x, hHi.symm ▸ hxG⟩), congrArg Subtype.val ((eH i).apply_symm_apply _)⟩
  have huniq_blk {y z : X} {G₁ G₂ : Finset X} (hG₁ : G₁ ∈ groups) (hG₂ : G₂ ∈ groups)
      (hneG : G₁ ≠ G₂) (hy : y ∈ G₁) (hz : z ∈ G₂) :
      #(blocks.filter fun A ↦ y ∈ A ∧ z ∈ A) = 1 :=
    hpair y z (fun heq ↦ hneG (hp.eq_of_mem hG₁ hG₂ hy (heq ▸ hz))) fun G hG ⟨hyG, hzG⟩ ↦
      hneG ((hp.eq_of_mem hG₁ hG hy hyG).trans (hp.eq_of_mem hG₂ hG hz hzG).symm)
  let pull (A : Finset X) : Finset Pt := univ.filter fun p ↦ x₁ p ∈ A
  let P (j : Fin 5) : Finset (Finset Pt) := (blocks.filter (x₀ j ∈ ·)).image pull
  have herase {j : Fin 5} {A : Finset X} (hA : A ∈ blocks) (hj : x₀ j ∈ A) :
      A.erase (x₀ j) = (pull A).map ⟨x₁, hx₁_inj⟩ := by
    ext y
    simp only [mem_erase, mem_map, Function.Embedding.coeFn_mk, pull, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨hy_ne, hyA⟩
      have hyG₀ : y ∉ G₀ := fun hy0 ↦ by
        have h2 : 2 ≤ #(A ∩ G₀) := by
          simpa [card_pair hy_ne] using card_le_card (subset_inter
            (insert_subset hyA (singleton_subset_iff.mpr hj))
            (insert_subset hy0 (singleton_subset_iff.mpr (eG₀ j).2)))
        have h1 := hcap A hA G₀ hG₀; omega
      obtain ⟨p, rfl⟩ := hx₁_surj hyG₀; exact ⟨p, hyA, rfl⟩
    · rintro ⟨p, hpA, rfl⟩; exact ⟨fun heq ↦ hx₁_not_G₀ p (heq ▸ (eG₀ j).2), hpA⟩
  have hpull_tr {A : Finset X} (hAb : A ∈ blocks) (i : Fin 6) :
      ¬ ((i, 0) ∈ pull A ∧ (i, 1) ∈ pull A) := fun ⟨hi0, hi1⟩ ↦ by
    have hne01 : x₁ (i, 0) ≠ x₁ (i, 1) := hx₁_inj.ne (by simp)
    have h2 : 2 ≤ #(A ∩ H i) := by
      simpa [card_pair hne01] using card_le_card (subset_inter
        (insert_subset (mem_filter.mp hi0).2 (singleton_subset_iff.mpr (mem_filter.mp hi1).2))
        (insert_subset (hx₁_mem (i, 0)) (singleton_subset_iff.mpr (hx₁_mem (i, 1)))))
    have h1 := hcap A hAb (H i) (hH_mem i); omega
  have hP : IsFiveClasses P := by
    refine ⟨fun j ↦ ?_, fun hT ↦ ?_, fun hT i ↦ ?_, fun j p ↦ ?_, fun {j T₁ T₂} h₁ h₂ hne ↦ ?_,
      fun {j₁ j₂ T₁ T₂} h₁ h₂ hne ↦ ?_⟩
    · have hinj : Set.InjOn pull (blocks.filter (x₀ j ∈ ·)) := fun A₁ hA₁ A₂ hA₂ hp_eq ↦ by
        obtain ⟨hA₁b, hj₁⟩ := mem_filter.mp hA₁; obtain ⟨hA₂b, hj₂⟩ := mem_filter.mp hA₂
        rw [← insert_erase hj₁, herase hA₁b hj₁, hp_eq, ← herase hA₂b hj₂, insert_erase hj₂]
      have hc :=
        h.three_mul_card_filter_mem_eq_two_mul hG₀ hm5 htwo6 (show x₀ j ∈ G₀ from (eG₀ j).2)
      dsimp only [P]; rw [card_image_of_injOn hinj]; omega
    · rcases mem_image.mp hT with ⟨A, hAf, rfl⟩; obtain ⟨hAb, hjA⟩ := mem_filter.mp hAf
      rw [← card_map ⟨x₁, hx₁_inj⟩, ← herase hAb hjA, card_erase_of_mem hjA, h.2 A hAb]
    · rcases mem_image.mp hT with ⟨A, hAf, rfl⟩; exact hpull_tr (mem_filter.mp hAf).1 i
    · obtain ⟨A, hAsing⟩ := card_eq_one.mp
        (huniq_blk (hH_mem p.1) hG₀ (hH_ne p.1) (hx₁_mem p) (eG₀ j).2)
      obtain ⟨hAb, hpA, hjA⟩ := mem_filter.mp (hAsing ▸ mem_singleton_self A)
      exact ⟨pull A, mem_image_of_mem _ (mem_filter.mpr ⟨hAb, hjA⟩),
        mem_filter.mpr ⟨mem_univ p, hpA⟩⟩
    · rcases mem_image.mp h₁ with ⟨A₁, hA₁f, rfl⟩; rcases mem_image.mp h₂ with ⟨A₂, hA₂f, rfl⟩
      obtain ⟨hA₁b, hj₁⟩ := mem_filter.mp hA₁f; obtain ⟨hA₂b, hj₂⟩ := mem_filter.mp hA₂f
      refine disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      obtain ⟨A, hAsing⟩ := card_eq_one.mp
        (huniq_blk (hH_mem p.1) hG₀ (hH_ne p.1) (hx₁_mem p) (eG₀ j).2)
      have heq1 : A₁ = A := mem_singleton.mp
        (show A₁ ∈ ({A} : Finset (Finset X)) from hAsing ▸
          mem_filter.mpr ⟨hA₁b, (mem_filter.mp hp₁).2, hj₁⟩)
      have heq2 : A₂ = A := mem_singleton.mp
        (show A₂ ∈ ({A} : Finset (Finset X)) from hAsing ▸
          mem_filter.mpr ⟨hA₂b, (mem_filter.mp hp₂).2, hj₂⟩)
      rw [heq1, heq2]
    · rcases mem_image.mp h₁ with ⟨A₁, hA₁f, rfl⟩; rcases mem_image.mp h₂ with ⟨A₂, hA₂f, rfl⟩
      obtain ⟨hA₁b, hj₁⟩ := mem_filter.mp hA₁f; obtain ⟨hA₂b, hj₂⟩ := mem_filter.mp hA₂f
      by_contra! hgt
      obtain ⟨p, hp_in, q, hq_in, hpq⟩ := one_lt_card.mp hgt
      obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hp_in; obtain ⟨hq₁, hq₂⟩ := mem_inter.mp hq_in
      have hp1q1 : p.1 ≠ q.1 := fun heq ↦ by
        rcases p with ⟨i, bp⟩; rcases q with ⟨i', bq⟩; dsimp at heq; subst heq
        fin_cases bp <;> fin_cases bq
        · exact hpq rfl
        · exact hpull_tr hA₁b i ⟨hp₁, hq₁⟩
        · exact hpull_tr hA₁b i ⟨hq₁, hp₁⟩
        · exact hpq rfl
      obtain ⟨A, hAsing⟩ := card_eq_one.mp (huniq_blk (hH_mem p.1) (hH_mem q.1)
        (fun heq ↦ hp1q1 (eGrps.injective (Subtype.ext heq))) (hx₁_mem p) (hx₁_mem q))
      have heq1 : A₁ = A := mem_singleton.mp
        (show A₁ ∈ ({A} : Finset (Finset X)) from hAsing ▸
          mem_filter.mpr ⟨hA₁b, (mem_filter.mp hp₁).2, (mem_filter.mp hq₁).2⟩)
      have heq2 : A₂ = A := mem_singleton.mp
        (show A₂ ∈ ({A} : Finset (Finset X)) from hAsing ▸
          mem_filter.mpr ⟨hA₂b, (mem_filter.mp hp₂).2, (mem_filter.mp hq₂).2⟩)
      rw [heq1, ← heq2] at hj₁
      have h2 : 2 ≤ #(A₂ ∩ G₀) := by
        simpa [card_pair (hx₀_inj.ne hne)] using card_le_card (subset_inter
          (insert_subset hj₁ (singleton_subset_iff.mpr hj₂))
          (insert_subset (eG₀ j₁).2 (singleton_subset_iff.mpr (eG₀ j₂).2)))
      have h1 := hcap A₂ hA₂b G₀ hG₀; omega
  exact not_exts ⟨P, hP, fun j ↦ Classical.choose_spec (hP.covers j (0, 0))⟩

end SixFiveNonexistence

/-- Specialization refuting the existence of a uniform $4$-GDD of type $2^6 5^1$ on `Fin 17`. -/
public theorem not_exists_isUniformSetGDD_four_six_five_fin :
    ¬ ∃ groups blocks : Finset (Finset (Fin 17)),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne 6 5 groups :=
  not_exists_isUniformSetGDD_four_six_five

end BlockDesign
