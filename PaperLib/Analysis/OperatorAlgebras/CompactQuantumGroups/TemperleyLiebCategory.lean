module

public import PaperLib.Analysis.OperatorAlgebras.CompactQuantumGroups.ColoredTemperleyLieb

/-!
# Category Closure and Through-Strand Structure of Colored Temperley–Lieb Morphisms

Dagger-category closure and through-strand structural theorems for the involution-colored
Temperley–Lieb morphism spaces `PaperLib.CStarAlgebra.tlHomSpace`.

## Main definitions

- `PaperLib.CStarAlgebra.throughCount`: number of through-strands of a partition on `Fin (k + ℓ)`.

## Main results

- `PaperLib.CStarAlgebra.id_mem_tlHomSpace`, `PaperLib.CStarAlgebra.adjoint_mem_tlHomSpace`,
  `PaperLib.CStarAlgebra.comp_mem_tlHomSpace`, `PaperLib.CStarAlgebra.cupAdjCLM_mem_tlHomSpace`,
  and `PaperLib.CStarAlgebra.capAdjCLM_mem_tlHomSpace`: dagger-category closure.
- `PaperLib.CStarAlgebra.exists_innermost_right_cap` and
  `PaperLib.CStarAlgebra.exists_innermost_left_cup`: innermost cap/cup extraction.
- `PaperLib.CStarAlgebra.eq_id_of_throughCount_eq`,
  `PaperLib.CStarAlgebra.eq_of_throughCount_eq_left_right`, and
  `PaperLib.CStarAlgebra.exists_through_factorization`: through-strand rigidity and factorization.

## References

- T. Banica, *Théorie des représentations du groupe quantique compact libre $O(n)$*,
  C. R. Acad. Sci. Paris Sér. I Math. **322** (1996), 241–244.
- T. Banica, *Le groupe quantique compact libre $U(n)$*,
  Commun. Math. Phys. **190** (1997), 143–172.
- T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*,
  Adv. Math. **222** (2009), 1461–1501.
-/

public section

namespace PaperLib.CStarAlgebra

open scoped ComplexOrder InnerProductSpace

/-! ### Private Pairing-Involution and Reindexing Helpers -/

private theorem mem_invPairings_iff_all {α : Type*} {inv : α → α} {k : ℕ} {c : Fin k → α}
    {π : Finpartition (Finset.univ : Finset (Fin k))} :
    π ∈ invPairings inv c ↔
      π.IsNoncrossing ∧ π.IsPairing ∧
        ∀ {a b : Fin k}, {a, b} ∈ π.parts → c a = inv (c b) := by
  rw [mem_invPairings, isInvPairing_iff]

private theorem isPairing_of_mem_invPairings {α : Type*} {inv : α → α} {k : ℕ} {c : Fin k → α}
    {π : Finpartition (Finset.univ : Finset (Fin k))} (hπ : π ∈ invPairings inv c) :
    π.IsPairing :=
  (mem_invPairings_iff_all.mp hπ).2.1

private def mkPairingOfInv {n : ℕ} (f : Fin n → Fin n)
    (hinv : Function.Involutive f) (_hne : ∀ x, f x ≠ x) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := Finset.univ.image fun x : Fin n ↦ ({x, f x} : Finset (Fin n))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, -, rfl⟩
    change Disjoint ({x, f x} : Finset (Fin n)) {y, f y}
    rw [Finset.disjoint_left]; intro z hzA hzB; apply hAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
    rcases hzA with rfl | rfl <;> rcases hzB with rfl | hzy
    · rfl
    · rw [hzy, hinv y, Finset.pair_comm]
    · rw [hinv x, Finset.pair_comm]
    · rw [hinv.injective hzy]
  sup_parts := by
    ext x; rw [Finset.sup_eq_biUnion]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨{x, f x}, ⟨x, rfl⟩, Finset.mem_insert_self x _⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x h; have hx : x ∈ ({x, f x} : Finset (Fin n)) := Finset.mem_insert_self x _
    rw [h] at hx; exact Finset.notMem_empty x hx

private theorem mem_parts_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {B : Finset (Fin n)} :
    B ∈ (mkPairingOfInv f hinv hne).parts ↔ ∃ x : Fin n, {x, f x} = B := by
  simp [mkPairingOfInv]

private theorem pair_mem_parts_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {a b : Fin n} :
    {a, b} ∈ (mkPairingOfInv f hinv hne).parts ↔ b = f a := by
  rw [mem_parts_mkPairingOfInv]
  refine ⟨?_, fun h ↦ ⟨a, by rw [h]⟩⟩
  rintro ⟨x, hx⟩
  have ha : a ∈ ({x, f x} : Finset (Fin n)) := by rw [hx]; simp
  have hxmem : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hx]; simp
  have hfxmem : f x ∈ ({a, b} : Finset (Fin n)) := by rw [← hx]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hxmem hfxmem
  rcases ha with rfl | rfl
  · exact hfxmem.elim (fun h ↦ (hne a h).elim) Eq.symm
  · exact hxmem.elim (fun h ↦ (hne x h.symm).elim) (fun h ↦ by rw [hinv x, h])

private theorem isPairing_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    (mkPairingOfInv f hinv hne).IsPairing := by
  rw [Finpartition.isPairing_iff]; intro B hB
  rcases (mem_parts_mkPairingOfInv hinv hne).mp hB with ⟨x, rfl⟩
  exact Finset.card_pair (hne x).symm

private theorem sameBlock_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {a b : Fin n} :
    (mkPairingOfInv f hinv hne).SameBlock a b ↔ b = a ∨ b = f a := by
  rw [Finpartition.sameBlock_iff]
  refine ⟨fun ⟨B, hB, ha, hb⟩ ↦ ?_, ?_⟩
  · rcases (mem_parts_mkPairingOfInv hinv hne).mp hB with ⟨x, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (hinv _).symm
    · exact Or.inl rfl
  · rintro (h | h) <;>
      exact ⟨{a, f a}, (mem_parts_mkPairingOfInv hinv hne).mpr ⟨a, rfl⟩, by simp, by simp [h]⟩

private theorem toSetoid_le_ker_mkPairingOfInv {n : ℕ} {β : Type*} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) (i : Fin n → β) :
    (mkPairingOfInv f hinv hne).toSetoid ≤
      Setoid.ker (fun a : ↥(Finset.univ : Finset (Fin n)) ↦ i a.1) ↔
      ∀ x : Fin n, i (f x) = i x := by
  refine ⟨fun h x ↦ (h ((Finpartition.toSetoid_r_iff _ ⟨x, Finset.mem_univ _⟩
      ⟨f x, Finset.mem_univ _⟩).mpr ((sameBlock_mkPairingOfInv hinv hne).mpr (Or.inr rfl)))).symm,
    fun h a b hab ↦ ?_⟩
  rw [Finpartition.toSetoid_r_iff, sameBlock_mkPairingOfInv] at hab
  rcases hab with hba | hba
  · exact congrArg i hba.symm
  · change i a.1 = i b.1; rw [hba, h a.1]

private theorem isNoncrossing_mkPairingOfInv_iff {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    (mkPairingOfInv f hinv hne).IsNoncrossing ↔
      ∀ a b : Fin n, a < b → b < f a → a < f b ∧ f b < f a := by
  rw [Finpartition.isNoncrossing_iff]
  constructor
  · intro hnc a b hab hbfa
    have hB := (mem_parts_mkPairingOfInv hinv hne).mpr ⟨a, rfl⟩
    have hC := (mem_parts_mkPairingOfInv hinv hne).mpr ⟨b, rfl⟩
    have hneBC : ({a, f a} : Finset (Fin n)) ≠ {b, f b} := fun heq ↦ by
      have hb : b ∈ ({a, f a} : Finset (Fin n)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> exact lt_irrefl _ (by assumption)
    have hfb_ne_a : f b ≠ a := fun h ↦ hneBC (by rw [← h, hinv b, Finset.pair_comm])
    have hfb_ne_fa : f b ≠ f a := fun h ↦ (ne_of_lt hab) (hinv.injective h.symm)
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
    · push Not at hle
      exact hneBC (hnc _ hC _ hB (f b) (by simp) a (by simp) b (by simp) (f a) (by simp)
        (lt_of_le_of_ne hle hfb_ne_a) hab hbfa).symm
    · push Not at hle
      exact hneBC (hnc _ hB _ hC a (by simp) b (by simp) (f a) (by simp) (f b) (by simp)
        hab hbfa (lt_of_le_of_ne hle hfb_ne_fa.symm))
  · intro h B hB C hC a ha b hb c hc d hd hab hbc hcd
    rcases (mem_parts_mkPairingOfInv hinv hne).mp hB with ⟨x, rfl⟩
    rcases (mem_parts_mkPairingOfInv hinv hne).mp hC with ⟨y, rfl⟩
    have hpair : ∀ {u v w : Fin n}, u ∈ ({w, f w} : Finset (Fin n)) →
        v ∈ ({w, f w} : Finset (Fin n)) → u < v → v = f u := by
      intro u v w hu hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (lt_irrefl _ huv).elim
      · rfl
      · exact (hinv _).symm
      · exact (lt_irrefl _ huv).elim
    have hca : c = f a := hpair ha hc (hab.trans hbc)
    have hdb : d = f b := hpair hb hd (hbc.trans hcd)
    subst hca hdb; exact (lt_irrefl _ (hcd.trans (h a b hab hbc).2)).elim

private noncomputable def partner {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (hπ : π.IsPairing) (x : Fin n) : Fin n :=
  (hπ.existsUnique_partner (Finset.mem_univ x)).choose

private theorem partner_mem_parts {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) (x : Fin n) :
    {x, partner π hπ x} ∈ π.parts :=
  (hπ.existsUnique_partner (Finset.mem_univ x)).choose_spec.1.2

private theorem partner_ne {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) (x : Fin n) :
    partner π hπ x ≠ x :=
  (Finset.mem_erase.mp (hπ.existsUnique_partner (Finset.mem_univ x)).choose_spec.1.1).1

private theorem partner_eq_of_mem_parts {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) {x y : Fin n}
    (hxy : {x, y} ∈ π.parts) : partner π hπ x = y := by
  have hne : y ≠ x := fun h ↦ by
    subst h; have hcard := (Finpartition.isPairing_iff.mp hπ) {y, y} hxy; simp at hcard
  exact ((hπ.existsUnique_partner (Finset.mem_univ x)).choose_spec.2 y
    ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩, hxy⟩).symm

private theorem partner_involutive {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) :
    Function.Involutive (partner π hπ) := fun x ↦
  partner_eq_of_mem_parts hπ (by rw [Finset.pair_comm]; exact partner_mem_parts hπ x)

private theorem mkPairingOfInv_partner {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) :
    mkPairingOfInv (partner π hπ) (partner_involutive hπ) (partner_ne hπ) = π := by
  ext B; rw [mem_parts_mkPairingOfInv]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ partner_mem_parts hπ x, fun hB ↦ ?_⟩
  rcases Finset.card_eq_two.mp ((Finpartition.isPairing_iff.mp hπ) B hB) with ⟨x, y, -, rfl⟩
  exact ⟨x, by rw [partner_eq_of_mem_parts hπ hB]⟩

private theorem toSetoid_le_ker_iff_partner {n : ℕ} {β : Type*}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) (i : Fin n → β) :
    π.toSetoid ≤ Setoid.ker (fun a : ↥(Finset.univ : Finset (Fin n)) ↦ i a.1) ↔
      ∀ x : Fin n, i (partner π hπ x) = i x := by
  conv_lhs => rw [← mkPairingOfInv_partner hπ]
  exact toSetoid_le_ker_mkPairingOfInv (partner_involutive hπ) (partner_ne hπ) i

private theorem isNoncrossing_iff_partner {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) :
    π.IsNoncrossing ↔
      ∀ a b : Fin n, a < b → b < partner π hπ a →
        a < partner π hπ b ∧ partner π hπ b < partner π hπ a := by
  conv_lhs => rw [← mkPairingOfInv_partner hπ]
  exact isNoncrossing_mkPairingOfInv_iff (partner_involutive hπ) (partner_ne hπ)

private def unskipAdj {m : ℕ} (p : Fin (m + 1)) (x : Fin (m + 2))
    (h1 : x ≠ p.castSucc) (h2 : x ≠ p.succ) : Fin m :=
  ⟨if x.val < p.val then x.val else x.val - 2, by
    have : x.val ≠ p.val := fun h ↦ h1 (Fin.ext h)
    have : x.val ≠ p.val + 1 := fun h ↦ h2 (Fin.ext h)
    split_ifs <;> omega⟩

private theorem skipAdj_unskipAdj {m : ℕ} (p : Fin (m + 1)) (x : Fin (m + 2))
    (h1 : x ≠ p.castSucc) (h2 : x ≠ p.succ) :
    skipAdj p (unskipAdj p x h1 h2) = x := by
  apply Fin.ext
  have : x.val ≠ p.val := fun h ↦ h1 (Fin.ext h)
  have : x.val ≠ p.val + 1 := fun h ↦ h2 (Fin.ext h)
  simp only [val_skipAdj, unskipAdj]; split_ifs <;> omega

private theorem single_one_apply {ι : Type*} [DecidableEq ι] (j i : ι) :
    EuclideanSpace.single j (1 : ℂ) i = if i = j then 1 else 0 := by simp

private theorem inner_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v : EuclideanSpace ℂ ι) : ⟪EuclideanSpace.single i (1 : ℂ), v⟫_ℂ = v i := by
  rw [EuclideanSpace.inner_single_left]; simp

private theorem sum_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : ∑ j : ι, v j • EuclideanSpace.single j (1 : ℂ) = v := by
  ext i; simp [Pi.single_apply]

private theorem ite_eq_ite_of_iff {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) (a b : α) : @ite α P dP a b = @ite α Q dQ a b := by
  cases dP with
  | isTrue hp => cases dQ with | isTrue _ => rfl | isFalse hq => exact (hq (h.mp hp)).elim
  | isFalse hp => cases dQ with | isTrue hq => exact (hp (h.mpr hq)).elim | isFalse _ => rfl

private theorem eq_of_bendOp_revAppend_eq (N : ℕ) {k ℓ : ℕ}
    {S T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (h : ∀ i j, bendOp N S (revAppend i j) = bendOp N T (revAppend i j)) : S = T := by
  apply (bendOp N).injective; ext x; rw [← revAppend_revLeft_splitRight x]; exact h _ _

private theorem reindexFinCLM_mem_invPartSpan (N : ℕ) {α : Type*} {inv : α → α} {a b : ℕ}
    (h : a = b) {c₁ : Fin a → α} {c₂ : Fin b → α}
    (hc : ∀ t : Fin b, c₂ t = c₁ (finCongr h.symm t))
    {ξ : EuclideanSpace ℂ (Fin a → Fin N)} (hξ : ξ ∈ invPartSpan N inv c₁) :
    reindexFinCLM N h ξ ∈ invPartSpan N inv c₂ := by
  subst h; have hceq : c₂ = c₁ := funext fun t ↦ by simpa using hc t
  simpa [hceq] using hξ

private theorem rev_castAdd_self (k : ℕ) (t : Fin k) :
    (Fin.castAdd k t).rev = Fin.natAdd k t.rev :=
  Fin.ext (by simp [Fin.val_rev]; omega)

private theorem rev_natAdd_self (k : ℕ) (t : Fin k) :
    (Fin.natAdd k t).rev = Fin.castAdd k t.rev :=
  Fin.ext (by simp [Fin.val_rev]; omega)

/-! ### Section 1: Category Closure of `tlHomSpace` -/

private def rainbowPairing (k : ℕ) : Finpartition (Finset.univ : Finset (Fin (k + k))) :=
  mkPairingOfInv Fin.rev Fin.rev_involutive fun x h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_rev] at hv; omega

private theorem rainbowPairing_mem_invPairings {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    rainbowPairing k ∈ invPairings inv (invRevAppend inv c c) := by
  rw [mem_invPairings_iff_all]; refine ⟨?_, isPairing_mkPairingOfInv _ _, ?_⟩
  · rw [rainbowPairing, isNoncrossing_mkPairingOfInv_iff]
    intro a b hab hbfa; simp only [Fin.lt_def, Fin.val_rev] at hab hbfa ⊢; omega
  · intro a b hab; rw [rainbowPairing, pair_mem_parts_mkPairingOfInv] at hab; subst hab
    refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) a
    · rw [rev_castAdd_self, invRevAppend_castAdd, invRevAppend_natAdd]
    · rw [rev_natAdd_self, invRevAppend_natAdd, invRevAppend_castAdd, Fin.rev_rev, hinv]

private theorem diagramOp_rainbowPairing (N k : ℕ) :
    diagramOp N (rainbowPairing k) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k → Fin N)) := by
  apply eq_of_bendOp_revAppend_eq N; intro i j
  rw [bendOp_diagramOp, invPartVec_apply, bendOp_apply_revAppend, ContinuousLinearMap.id_apply,
    inner_single_one, single_one_apply]
  classical
  rw [Setoid.kroneckerDelta_def, rainbowPairing, toSetoid_le_ker_mkPairingOfInv]
  refine ite_eq_ite_of_iff ⟨fun h ↦ funext fun t ↦ ?_, ?_⟩ (1 : ℂ) 0
  · have ht := h (Fin.natAdd k t)
    rwa [rev_natAdd_self, revAppend_castAdd, revAppend_natAdd, Fin.rev_rev] at ht
  · rintro rfl x
    exact Fin.addCases (fun _ ↦ by rw [rev_castAdd_self, revAppend_natAdd, revAppend_castAdd])
      (fun _ ↦ by rw [rev_natAdd_self, revAppend_castAdd, revAppend_natAdd, Fin.rev_rev]) x

/-- The identity operator belongs to `tlHomSpace N inv c c` for every color word `c`. -/
theorem id_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k → Fin N)) ∈ tlHomSpace N inv c c := by
  rw [← diagramOp_rainbowPairing N k]
  exact diagramOp_mem_tlHomSpace N (rainbowPairing_mem_invPairings hinv c)

private def adjIndexEquiv (k ℓ : ℕ) : Fin (ℓ + k) ≃ Fin (k + ℓ) :=
  (finCongr (add_comm ℓ k)).trans Fin.revPerm

private theorem adjIndexEquiv_castAdd (k ℓ : ℕ) (t : Fin ℓ) :
    adjIndexEquiv k ℓ (Fin.castAdd k t) = Fin.natAdd k t.rev :=
  Fin.ext (by simp [adjIndexEquiv, Fin.val_rev]; omega)

private theorem adjIndexEquiv_natAdd (k ℓ : ℕ) (t : Fin k) :
    adjIndexEquiv k ℓ (Fin.natAdd ℓ t) = Fin.castAdd ℓ t.rev :=
  Fin.ext (by simp [adjIndexEquiv, Fin.val_rev]; omega)

private theorem strictAnti_adjIndexEquiv (k ℓ : ℕ) : StrictAnti (adjIndexEquiv k ℓ) := by
  intro a b hab
  simp only [adjIndexEquiv, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
    Fin.lt_def, Fin.val_rev, Fin.val_cast] at hab ⊢; omega

private theorem revAppend_comp_adjIndexEquiv {β : Type*} {k ℓ : ℕ}
    (i : Fin k → β) (j : Fin ℓ → β) (x : Fin (ℓ + k)) :
    revAppend i j (adjIndexEquiv k ℓ x) = revAppend j i x :=
  Fin.addCases (fun _ ↦ by rw [adjIndexEquiv_castAdd, revAppend_natAdd, revAppend_castAdd])
    (fun _ ↦ by rw [adjIndexEquiv_natAdd, revAppend_castAdd, revAppend_natAdd, Fin.rev_rev]) x

private theorem invRevAppend_comp_adjIndexEquiv {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} (c : Fin k → α) (c' : Fin ℓ → α)
    (x : Fin (ℓ + k)) :
    inv (invRevAppend inv c c' (adjIndexEquiv k ℓ x)) = invRevAppend inv c' c x :=
  Fin.addCases (fun _ ↦ by rw [adjIndexEquiv_castAdd, invRevAppend_natAdd, invRevAppend_castAdd])
    (fun _ ↦ by rw [adjIndexEquiv_natAdd, invRevAppend_castAdd, invRevAppend_natAdd,
      Fin.rev_rev, hinv]) x

private noncomputable def revFun {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) (hπ : π.IsPairing)
    (x : Fin (ℓ + k)) : Fin (ℓ + k) :=
  (adjIndexEquiv k ℓ).symm (partner π hπ (adjIndexEquiv k ℓ x))

private theorem revFun_involutive {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) (hπ : π.IsPairing) :
    Function.Involutive (revFun π hπ) := fun x ↦ by
  simp [revFun, partner_involutive hπ (adjIndexEquiv k ℓ x)]

private theorem revFun_ne {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) (hπ : π.IsPairing)
    (x : Fin (ℓ + k)) : revFun π hπ x ≠ x := fun h ↦
  partner_ne hπ (adjIndexEquiv k ℓ x) (by
    have := congrArg (adjIndexEquiv k ℓ) h; simpa [revFun] using this)

private noncomputable def revPairing {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) (hπ : π.IsPairing) :
    Finpartition (Finset.univ : Finset (Fin (ℓ + k))) :=
  mkPairingOfInv (revFun π hπ) (revFun_involutive π hπ) (revFun_ne π hπ)

private theorem revPairing_mem_invPairings {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} {c : Fin k → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c')) :
    revPairing π (isPairing_of_mem_invPairings hπ) ∈ invPairings inv (invRevAppend inv c' c) := by
  rcases mem_invPairings_iff_all.mp hπ with ⟨hnc, hp, hcol⟩
  rw [mem_invPairings_iff_all]; refine ⟨?_, isPairing_mkPairingOfInv _ _, ?_⟩
  · rw [revPairing, isNoncrossing_mkPairingOfInv_iff]; intro a b hab hbfa
    set e := adjIndexEquiv k ℓ; have he : StrictAnti e := strictAnti_adjIndexEquiv k ℓ
    have h1 : partner π hp (e a) < e b := by simpa [e, revFun] using he hbfa
    have h2 : e b < partner π hp (partner π hp (e a)) := by
      rw [partner_involutive hp]; exact he hab
    have ⟨h3, h4⟩ := (isNoncrossing_iff_partner hp).mp hnc _ _ h1 h2
    rw [partner_involutive hp] at h4
    have he_rev : ∀ u v, e u < e v → v < u := fun u v h ↦ by_contra fun hle ↦ by
      push Not at hle; exact lt_irrefl _ (lt_of_lt_of_le h (he.antitone hle))
    exact ⟨he_rev _ _ (by simpa [e, revFun] using h4), he_rev _ _ (by simpa [e, revFun] using h3)⟩
  · intro a b hab; rw [revPairing, pair_mem_parts_mkPairingOfInv] at hab; subst hab
    have hpart := hcol (partner_mem_parts hp (adjIndexEquiv k ℓ a))
    rw [← invRevAppend_comp_adjIndexEquiv hinv c c' a,
      ← invRevAppend_comp_adjIndexEquiv hinv c c' (revFun π hp a),
      revFun, Equiv.apply_symm_apply, hpart, hinv]

private theorem adjoint_diagramOp_eq (N : ℕ) {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing) :
    (diagramOp N π).adjoint = diagramOp N (revPairing π hπ) := by
  apply eq_of_bendOp_revAppend_eq N; intro j i
  rw [bendOp_apply_revAppend, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    diagramOp_matrix_entry, bendOp_diagramOp, invPartVec_apply]
  classical
  rw [Setoid.kroneckerDelta_def, Setoid.kroneckerDelta_def,
    toSetoid_le_ker_iff_partner hπ, revPairing, toSetoid_le_ker_mkPairingOfInv]
  have hiff :
      (∀ x : Fin (k + ℓ), revAppend i j (partner π hπ x) = revAppend i j x) ↔
      (∀ y : Fin (ℓ + k), revAppend j i (revFun π hπ y) = revAppend j i y) := by
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · rw [← revAppend_comp_adjIndexEquiv i j, revFun, Equiv.apply_symm_apply,
        ← revAppend_comp_adjIndexEquiv i j]; exact h (adjIndexEquiv k ℓ y)
    · have hy := h ((adjIndexEquiv k ℓ).symm x)
      rw [← revAppend_comp_adjIndexEquiv i j, ← revAppend_comp_adjIndexEquiv i j] at hy
      simpa [revFun] using hy
  rw [ite_eq_ite_of_iff (dQ := Classical.dec _) hiff (1 : ℂ) 0]; split_ifs <;> simp

/-- The Temperley–Lieb morphism spaces are closed under Hilbert-space adjoints. -/
theorem adjoint_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} {c : Fin k → α} {c' : Fin ℓ → α}
    {T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c') :
    T.adjoint ∈ tlHomSpace N inv c' c := by
  rw [tlHomSpace_eq_span_diagramOp] at hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    rw [adjoint_diagramOp_eq N (isPairing_of_mem_invPairings hπ)]
    exact diagramOp_mem_tlHomSpace N (revPairing_mem_invPairings hinv hπ)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-! ### Composition Closure via Iterated Middle Contraction -/

private noncomputable def disjointUnionFun {a b : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin a))) (hπ : π.IsPairing)
    (σ : Finpartition (Finset.univ : Finset (Fin b))) (hσ : σ.IsPairing) :
    Fin (a + b) → Fin (a + b) :=
  Fin.addCases (fun x ↦ Fin.castAdd b (partner π hπ x))
    (fun y ↦ Fin.natAdd a (partner σ hσ y))

private theorem disjointUnionFun_involutive {a b : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin a))) (hπ : π.IsPairing)
    (σ : Finpartition (Finset.univ : Finset (Fin b))) (hσ : σ.IsPairing) :
    Function.Involutive (disjointUnionFun π hπ σ hσ) := fun z ↦
  Fin.addCases (fun x ↦ by simp [disjointUnionFun, partner_involutive hπ x])
    (fun y ↦ by simp [disjointUnionFun, partner_involutive hσ y]) z

private theorem disjointUnionFun_ne {a b : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin a))) (hπ : π.IsPairing)
    (σ : Finpartition (Finset.univ : Finset (Fin b))) (hσ : σ.IsPairing)
    (z : Fin (a + b)) : disjointUnionFun π hπ σ hσ z ≠ z :=
  Fin.addCases
    (fun x h ↦ partner_ne hπ x (Fin.castAdd_injective a b (by simpa [disjointUnionFun] using h)))
    (fun y h ↦ partner_ne hσ y (Fin.natAdd_injective b a (by simpa [disjointUnionFun] using h))) z

private noncomputable def disjointUnionPairing {a b : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin a))) (hπ : π.IsPairing)
    (σ : Finpartition (Finset.univ : Finset (Fin b))) (hσ : σ.IsPairing) :
    Finpartition (Finset.univ : Finset (Fin (a + b))) :=
  mkPairingOfInv (disjointUnionFun π hπ σ hσ)
    (disjointUnionFun_involutive π hπ σ hσ) (disjointUnionFun_ne π hπ σ hσ)

private theorem disjointUnionPairing_mem_invPairings {α : Type*} {inv : α → α}
    {a b : ℕ} {c₁ : Fin a → α} {c₂ : Fin b → α}
    {π : Finpartition (Finset.univ : Finset (Fin a))} (hπ : π ∈ invPairings inv c₁)
    {σ : Finpartition (Finset.univ : Finset (Fin b))} (hσ : σ ∈ invPairings inv c₂) :
    disjointUnionPairing π (isPairing_of_mem_invPairings hπ)
        σ (isPairing_of_mem_invPairings hσ) ∈
      invPairings inv (Fin.append c₁ c₂) := by
  rcases mem_invPairings_iff_all.mp hπ with ⟨hnc1, hp1, hcol1⟩
  rcases mem_invPairings_iff_all.mp hσ with ⟨hnc2, hp2, hcol2⟩
  rw [mem_invPairings_iff_all]; refine ⟨?_, isPairing_mkPairingOfInv _ _, ?_⟩
  · rw [disjointUnionPairing, isNoncrossing_mkPairingOfInv_iff]; intro x y hxy hyfx
    refine Fin.addCases (fun x' ↦ ?_) (fun x' ↦ ?_) x hxy hyfx
    · intro hxy hyfx; simp only [disjointUnionFun, Fin.addCases_left] at hyfx ⊢
      let y' : Fin a := ⟨y.val, lt_trans hyfx (partner π hp1 x').isLt⟩
      have hy_eq : y = Fin.castAdd b y' := Fin.ext rfl
      rw [hy_eq] at hxy hyfx ⊢; simp only [Fin.addCases_left]
      exact (isNoncrossing_iff_partner hp1).mp hnc1 x' y' hxy hyfx
    · intro hxy hyfx; simp only [disjointUnionFun, Fin.addCases_right] at hyfx ⊢
      have hyle : a ≤ y.val := le_trans (Nat.le_add_right a x'.val) (le_of_lt hxy)
      let y' : Fin b := ⟨y.val - a, by omega⟩
      have hy_eq : y = Fin.natAdd a y' := Fin.ext (by simp [y']; omega)
      rw [hy_eq] at hxy hyfx ⊢; simp only [Fin.addCases_right]
      have ⟨h1, h2⟩ := (isNoncrossing_iff_partner hp2).mp hnc2 x' y'
        (Fin.lt_def.mpr (by simp only [Fin.lt_def, Fin.val_natAdd] at hxy; omega))
        (Fin.lt_def.mpr (by simp only [Fin.lt_def, Fin.val_natAdd] at hyfx; omega))
      exact ⟨by simp only [Fin.lt_def, Fin.val_natAdd]; omega,
        by simp only [Fin.lt_def, Fin.val_natAdd]; omega⟩
  · intro x y hxy; rw [disjointUnionPairing, pair_mem_parts_mkPairingOfInv] at hxy; subst hxy
    refine Fin.addCases (fun x' ↦ ?_) (fun x' ↦ ?_) x
    · simp only [disjointUnionFun, Fin.addCases_left, Fin.append_left]
      exact hcol1 (partner_mem_parts hp1 x')
    · simp only [disjointUnionFun, Fin.addCases_right, Fin.append_right]
      exact hcol2 (partner_mem_parts hp2 x')

private theorem invPartVec_disjointUnionPairing (N : ℕ) {a b : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin a))} (hπ : π.IsPairing)
    {σ : Finpartition (Finset.univ : Finset (Fin b))} (hσ : σ.IsPairing)
    (x : Fin a → Fin N) (y : Fin b → Fin N) :
    invPartVec N (disjointUnionPairing π hπ σ hσ) (Fin.append x y) =
      invPartVec N π x * invPartVec N σ y := by
  simp only [invPartVec_apply]; classical
  rw [Setoid.kroneckerDelta_def, Setoid.kroneckerDelta_def, Setoid.kroneckerDelta_def,
    disjointUnionPairing, toSetoid_le_ker_mkPairingOfInv,
    toSetoid_le_ker_iff_partner hπ, toSetoid_le_ker_iff_partner hσ]
  have hiff :
      (∀ z : Fin (a + b), Fin.append x y (disjointUnionFun π hπ σ hσ z) = Fin.append x y z) ↔
      (∀ u : Fin a, x (partner π hπ u) = x u) ∧ (∀ v : Fin b, y (partner σ hσ v) = y v) := by
    refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun v ↦ ?_⟩, fun ⟨hx, hy⟩ z ↦ ?_⟩
    · simpa [disjointUnionFun, Fin.append_left] using h (Fin.castAdd b u)
    · simpa [disjointUnionFun, Fin.append_right] using h (Fin.natAdd a v)
    · exact Fin.addCases (fun u ↦ by simpa [disjointUnionFun, Fin.append_left] using hx u)
        (fun v ↦ by simpa [disjointUnionFun, Fin.append_right] using hy v) z
  rw [ite_eq_ite_of_iff (dQ := Classical.dec _) hiff (1 : ℂ) 0]; split_ifs <;> simp_all

private def snocFunEquiv (β : Type*) (ℓ : ℕ) :
    ((Fin ℓ → β) × β) ≃ (Fin (ℓ + 1) → β) where
  toFun p := Fin.snoc p.1 p.2
  invFun j := (fun t ↦ j t.castSucc, j (Fin.last ℓ))
  left_inv p := by ext t <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv j := funext fun t ↦
    Fin.lastCases (by simp [Fin.snoc_last]) (fun s ↦ by simp [Fin.snoc_castSucc]) t

private theorem append_revAppend_snoc {β : Type*} {k ℓ m : ℕ}
    (i : Fin k → β) (j₀ : Fin ℓ → β) (r : β) (u : Fin m → β) :
    let hstep : (k + (ℓ + 1)) + ((ℓ + 1) + m) = ((k + ℓ) + (ℓ + m)) + 2 := by omega
    let p : Fin (((k + ℓ) + (ℓ + m)) + 1) := ⟨k + ℓ, by omega⟩
    extendAdj p (Fin.append (revAppend i j₀) (revAppend j₀ u)) r ∘ finCongr hstep =
      Fin.append (revAppend i (Fin.snoc j₀ r)) (revAppend (Fin.snoc j₀ r) u) := by
  intro hstep p; funext z; simp only [Function.comp_apply]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) z
  · rw [Fin.append_left]
    refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) a
    · have heq : finCongr hstep (Fin.castAdd (ℓ + 1 + m) (Fin.castAdd (ℓ + 1) t)) =
          skipAdj p (Fin.castAdd (ℓ + m) (Fin.castAdd ℓ t)) :=
        Fin.ext (by simp [val_skipAdj, p]; omega)
      rw [heq, extendAdj_skipAdj, Fin.append_left, revAppend_castAdd, revAppend_castAdd]
    · rw [revAppend_natAdd]
      refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · have heq : finCongr hstep (Fin.castAdd (ℓ + 1 + m) (Fin.natAdd k (Fin.last ℓ))) =
            p.castSucc := Fin.ext (by simp [p])
        rw [heq, extendAdj_castSucc, Fin.snoc_last]
      · have heq : finCongr hstep (Fin.castAdd (ℓ + 1 + m) (Fin.natAdd k s.castSucc)) =
            skipAdj p (Fin.castAdd (ℓ + m) (Fin.natAdd k s)) := Fin.ext (by simp [val_skipAdj, p])
        rw [heq, extendAdj_skipAdj, Fin.append_left, revAppend_natAdd, Fin.snoc_castSucc]
  · rw [Fin.append_right]
    refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) b
    · rw [revAppend_castAdd]
      refine Fin.cases ?_ (fun s ↦ ?_) t
      · have hrev : (0 : Fin (ℓ + 1)).rev = Fin.last ℓ := Fin.ext (by simp)
        have heq : finCongr hstep (Fin.natAdd (k + (ℓ + 1)) (Fin.castAdd m 0)) = p.succ :=
          Fin.ext (by simp [p]; omega)
        rw [heq, extendAdj_succ, hrev, Fin.snoc_last]
      · have hrev : s.succ.rev = s.rev.castSucc := Fin.ext (by simp [Fin.val_rev])
        have heq : finCongr hstep (Fin.natAdd (k + (ℓ + 1)) (Fin.castAdd m s.succ)) =
            skipAdj p (Fin.natAdd (k + ℓ) (Fin.castAdd m s)) :=
          Fin.ext (by simp [val_skipAdj, p]; omega)
        rw [heq, extendAdj_skipAdj, Fin.append_right, revAppend_castAdd, hrev, Fin.snoc_castSucc]
    · have heq : finCongr hstep (Fin.natAdd (k + (ℓ + 1)) (Fin.natAdd (ℓ + 1) t)) =
          skipAdj p (Fin.natAdd (k + ℓ) (Fin.natAdd ℓ t)) :=
        Fin.ext (by simp [val_skipAdj, p]; omega)
      rw [heq, extendAdj_skipAdj, Fin.append_right, revAppend_natAdd, revAppend_natAdd]

private theorem contractMid_mem_invPartSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ m : ℕ}
    {c : Fin k → α} {c' : Fin ℓ → α} {c'' : Fin m → α}
    {ξ : EuclideanSpace ℂ (Fin ((k + ℓ) + (ℓ + m)) → Fin N)}
    (hξ : ξ ∈ invPartSpan N inv
      (Fin.append (invRevAppend inv c c') (invRevAppend inv c' c''))) :
    WithLp.toLp 2 (fun x : Fin (k + m) → Fin N ↦ ∑ j : Fin ℓ → Fin N,
      ξ (Fin.append (revAppend (revLeft x) j) (revAppend j (splitRight x)))) ∈
      invPartSpan N inv (invRevAppend inv c c'') := by
  induction ℓ with
  | zero =>
    have h0 : (k + 0) + (0 + m) = k + m := by omega
    have hmem : reindexFinCLM N h0 ξ ∈ invPartSpan N inv (invRevAppend inv c c'') := by
      refine reindexFinCLM_mem_invPartSpan N h0 (fun t ↦ ?_) hξ
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
      · rw [show finCongr h0.symm (Fin.castAdd m a) = Fin.castAdd (0 + m) (Fin.castAdd 0 a) from
          Fin.ext (by simp), Fin.append_left, invRevAppend_castAdd, invRevAppend_castAdd]
      · rw [show finCongr h0.symm (Fin.natAdd k b) = Fin.natAdd (k + 0) (Fin.natAdd 0 b) from
          Fin.ext (by simp), Fin.append_right, invRevAppend_natAdd, invRevAppend_natAdd]
    have heq : reindexFinCLM N h0 ξ = WithLp.toLp 2 (fun x : Fin (k + m) → Fin N ↦
        ∑ j : Fin 0 → Fin N,
          ξ (Fin.append (revAppend (revLeft x) j) (revAppend j (splitRight x)))) := by
      ext x; rw [reindexFinCLM_apply]
      change ξ (x ∘ finCongr h0) = ∑ j : Fin 0 → Fin N, _
      rw [Fintype.sum_unique]; refine congrArg ξ (funext fun z ↦ ?_)
      conv_lhs => rw [Function.comp_apply, ← revAppend_revLeft_splitRight x]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) z
      · refine Fin.addCases (fun t ↦ ?_) (fun t ↦ Fin.elim0 t) a
        rw [show finCongr h0 (Fin.castAdd (0 + m) (Fin.castAdd 0 t)) = Fin.castAdd m t from
          Fin.ext (by simp), Fin.append_left, revAppend_castAdd, revAppend_castAdd]
      · refine Fin.addCases (fun t ↦ Fin.elim0 t) (fun t ↦ ?_) b
        rw [show finCongr h0 (Fin.natAdd (k + 0) (Fin.natAdd 0 t)) = Fin.natAdd k t from
          Fin.ext (by simp), Fin.append_right, revAppend_natAdd, revAppend_natAdd]
    rwa [← heq]
  | succ ℓ ih =>
    have hstep : (k + (ℓ + 1)) + ((ℓ + 1) + m) = ((k + ℓ) + (ℓ + m)) + 2 := by omega
    let p : Fin (((k + ℓ) + (ℓ + m)) + 1) := ⟨k + ℓ, by omega⟩
    let c_big : Fin (((k + ℓ) + (ℓ + m)) + 2) → α :=
      Fin.append (invRevAppend inv c c') (invRevAppend inv c' c'') ∘ finCongr hstep.symm
    let c'₀ : Fin ℓ → α := fun t ↦ c' t.castSucc
    have hξ₁ : reindexFinCLM N hstep ξ ∈ invPartSpan N inv c_big :=
      reindexFinCLM_mem_invPartSpan N hstep (fun _ ↦ rfl) hξ
    have hc_match : c_big p.castSucc = inv (c_big p.succ) := by
      simp only [c_big, Function.comp_apply]
      rw [show finCongr hstep.symm p.castSucc =
          Fin.castAdd ((ℓ + 1) + m) (Fin.natAdd k (Fin.last ℓ)) from Fin.ext (by simp [p]),
        show finCongr hstep.symm p.succ = Fin.natAdd (k + (ℓ + 1)) (Fin.castAdd m 0)
          from Fin.ext (by simp [p]; omega),
        Fin.append_left, Fin.append_right, invRevAppend_natAdd, invRevAppend_castAdd,
        show (0 : Fin (ℓ + 1)).rev = Fin.last ℓ from Fin.ext (by simp), hinv]
    have hskip : c_big ∘ skipAdj p =
        Fin.append (invRevAppend inv c c'₀) (invRevAppend inv c'₀ c'') := by
      funext z; simp only [Function.comp_apply, c_big]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) z
      · rw [Fin.append_left]
        refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) a
        · rw [show finCongr hstep.symm (skipAdj p (Fin.castAdd (ℓ + m) (Fin.castAdd ℓ t))) =
              Fin.castAdd ((ℓ + 1) + m) (Fin.castAdd (ℓ + 1) t) from
              Fin.ext (by simp [val_skipAdj, p]; omega),
            Fin.append_left, invRevAppend_castAdd, invRevAppend_castAdd]
        · rw [show finCongr hstep.symm (skipAdj p (Fin.castAdd (ℓ + m) (Fin.natAdd k t))) =
              Fin.castAdd ((ℓ + 1) + m) (Fin.natAdd k t.castSucc) from
              Fin.ext (by simp [val_skipAdj, p]),
            Fin.append_left, invRevAppend_natAdd, invRevAppend_natAdd]
      · rw [Fin.append_right]
        refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) b
        · rw [show finCongr hstep.symm (skipAdj p (Fin.natAdd (k + ℓ) (Fin.castAdd m t))) =
              Fin.natAdd (k + (ℓ + 1)) (Fin.castAdd m t.succ) from
              Fin.ext (by simp [val_skipAdj, p]; omega),
            Fin.append_right, invRevAppend_castAdd, invRevAppend_castAdd,
            show t.succ.rev = t.rev.castSucc from Fin.ext (by simp [Fin.val_rev])]
        · rw [show finCongr hstep.symm (skipAdj p (Fin.natAdd (k + ℓ) (Fin.natAdd ℓ t))) =
              Fin.natAdd (k + (ℓ + 1)) (Fin.natAdd (ℓ + 1) t) from
              Fin.ext (by simp [val_skipAdj, p]; omega),
            Fin.append_right, invRevAppend_natAdd, invRevAppend_natAdd]
    have hih := ih (c' := c'₀)
      (by rw [← hskip]; exact capAdjCLM_mem_invPartSpan N hinv hc_match hξ₁)
    have heq :
        WithLp.toLp 2 (fun x : Fin (k + m) → Fin N ↦ ∑ j₀ : Fin ℓ → Fin N,
          capAdjCLM N p (reindexFinCLM N hstep ξ)
            (Fin.append (revAppend (revLeft x) j₀) (revAppend j₀ (splitRight x)))) =
        WithLp.toLp 2 (fun x : Fin (k + m) → Fin N ↦ ∑ j : Fin (ℓ + 1) → Fin N,
          ξ (Fin.append (revAppend (revLeft x) j) (revAppend j (splitRight x)))) := by
      ext x
      change (∑ j₀ : Fin ℓ → Fin N, capAdjCLM N p (reindexFinCLM N hstep ξ)
        (Fin.append (revAppend (revLeft x) j₀) (revAppend j₀ (splitRight x)))) = _
      simp only [capAdjCLM_apply, reindexFinCLM_apply]
      rw [← (snocFunEquiv (Fin N) ℓ).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [snocFunEquiv, Equiv.coe_fn_mk]
      rw [append_revAppend_snoc (revLeft x) j₀ r (splitRight x)]
    rwa [← heq]

/-- The Temperley–Lieb morphism spaces are closed under composition of operators. -/
theorem comp_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ m : ℕ}
    {c : Fin k → α} {c' : Fin ℓ → α} {c'' : Fin m → α}
    {T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    {S : EuclideanSpace ℂ (Fin m → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin ℓ → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c') (hS : S ∈ tlHomSpace N inv c' c'') :
    T.comp S ∈ tlHomSpace N inv c c'' := by
  rw [tlHomSpace_eq_span_diagramOp] at hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    rw [tlHomSpace_eq_span_diagramOp] at hS
    induction hS using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨σ, hσ, rfl⟩
      rw [mem_tlHomSpace_iff]
      have hp1 := isPairing_of_mem_invPairings hπ
      have hp2 := isPairing_of_mem_invPairings hσ
      have hcon := contractMid_mem_invPartSpan N hinv
        (invPartVec_mem_invPartSpan N (disjointUnionPairing_mem_invPairings hπ hσ))
      have hbend :
          bendOp N ((diagramOp N π).comp (diagramOp N σ)) =
            WithLp.toLp 2 (fun x : Fin (k + m) → Fin N ↦ ∑ j : Fin ℓ → Fin N,
              invPartVec N (disjointUnionPairing π hp1 σ hp2)
                (Fin.append (revAppend (revLeft x) j) (revAppend j (splitRight x)))) := by
        ext x; rw [← revAppend_revLeft_splitRight x, bendOp_apply_revAppend]
        change ⟪EuclideanSpace.single (revLeft x) (1 : ℂ),
          diagramOp N π (diagramOp N σ (EuclideanSpace.single (splitRight x) (1 : ℂ)))⟫_ℂ =
          ∑ j : Fin ℓ → Fin N, invPartVec N (disjointUnionPairing π hp1 σ hp2)
            (Fin.append (revAppend (revLeft (revAppend (revLeft x) (splitRight x))) j)
              (revAppend j (splitRight (revAppend (revLeft x) (splitRight x)))))
        simp only [revLeft_revAppend, splitRight_revAppend]
        conv_lhs =>
          rw [← sum_smul_single (diagramOp N σ (EuclideanSpace.single (splitRight x) (1 : ℂ))),
            map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_right, invPartVec_disjointUnionPairing,
          ← bendOp_diagramOp N π, ← bendOp_diagramOp N σ,
          bendOp_apply_revAppend, bendOp_apply_revAppend, inner_single_one, inner_single_one,
          mul_comm]
      rwa [hbend]
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [ContinuousLinearMap.comp_add]; exact Submodule.add_mem _ hy₁ hy₂
    | smul a y _ hy => rw [ContinuousLinearMap.comp_smul]; exact Submodule.smul_mem _ a hy
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [ContinuousLinearMap.add_comp]; exact Submodule.add_mem _ hx₁ hx₂
  | smul a x _ hx => rw [ContinuousLinearMap.smul_comp]; exact Submodule.smul_mem _ a hx

/-- Every color-matched adjacent cup operator lies in `tlHomSpace`. -/
theorem cupAdjCLM_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    cupAdjCLM N p ∈ tlHomSpace N inv c (c ∘ skipAdj p) := by
  rw [mem_tlHomSpace_iff]
  have heq_len : (m + m) + 2 = (m + 2) + m := by omega
  let p' : Fin ((m + m) + 1) := ⟨m - p.val, by omega⟩
  let c_big : Fin ((m + m) + 2) → α :=
    invRevAppend inv c (c ∘ skipAdj p) ∘ finCongr heq_len
  have hcast : finCongr heq_len p'.castSucc = Fin.castAdd m p.succ.rev :=
    Fin.ext (by simp [p', Fin.val_rev])
  have hsucc : finCongr heq_len p'.succ = Fin.castAdd m p.castSucc.rev :=
    Fin.ext (by simp [p', Fin.val_rev]; omega)
  have hc_match : c_big p'.castSucc = inv (c_big p'.succ) := by
    simp only [c_big, Function.comp_apply, hcast, hsucc, invRevAppend_castAdd, Fin.rev_rev, hc]
    rw [hinv]
  have hskip_left : ∀ s : Fin m,
      finCongr heq_len (skipAdj p' (Fin.castAdd m s)) =
        Fin.castAdd m (skipAdj p s.rev).rev := fun s ↦ Fin.ext (by
    simp only [finCongr_apply, Fin.val_cast, val_skipAdj, Fin.val_castAdd, Fin.val_rev, p']
    split_ifs <;> omega)
  have hskip_right : ∀ s : Fin m,
      finCongr heq_len (skipAdj p' (Fin.natAdd m s)) = Fin.natAdd (m + 2) s := fun s ↦ Fin.ext (by
    simp only [finCongr_apply, Fin.val_cast, val_skipAdj, Fin.val_natAdd, p']; split_ifs <;> omega)
  have hskip_idx : ∀ (i : Fin (m + 2) → Fin N) (j : Fin m → Fin N),
      (revAppend i j ∘ finCongr heq_len) ∘ skipAdj p' = revAppend (i ∘ skipAdj p) j := by
    intro i j; funext z; simp only [Function.comp_apply]
    refine Fin.addCases (fun s ↦ ?_) (fun s ↦ ?_) z
    · rw [hskip_left, revAppend_castAdd, revAppend_castAdd, Fin.rev_rev]; rfl
    · rw [hskip_right, revAppend_natAdd, revAppend_natAdd]
  have hskip_col : c_big ∘ skipAdj p' = invRevAppend inv (c ∘ skipAdj p) (c ∘ skipAdj p) := by
    funext z; simp only [Function.comp_apply, c_big]
    refine Fin.addCases (fun s ↦ ?_) (fun s ↦ ?_) z
    · rw [hskip_left, invRevAppend_castAdd, invRevAppend_castAdd, Fin.rev_rev]; rfl
    · rw [hskip_right, invRevAppend_natAdd, invRevAppend_natAdd]
  have hid : bendOp N (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m → Fin N))) ∈
      invPartSpan N inv (c_big ∘ skipAdj p') := by
    rw [hskip_col]; exact (mem_tlHomSpace_iff N).mp (id_mem_tlHomSpace N hinv (c ∘ skipAdj p))
  have hre : reindexFinCLM N heq_len
      (cupAdjCLM N p' (bendOp N (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m → Fin N))))) ∈
      invPartSpan N inv (invRevAppend inv c (c ∘ skipAdj p)) :=
    reindexFinCLM_mem_invPartSpan N heq_len (fun t ↦ by simp [c_big])
      (cupAdjCLM_mem_invPartSpan N hinv hc_match hid)
  have hbend :
      bendOp N (cupAdjCLM N p) = reindexFinCLM N heq_len (cupAdjCLM N p'
        (bendOp N (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m → Fin N))))) := by
    ext x; rw [← revAppend_revLeft_splitRight x]
    set i := revLeft x; set j := splitRight x
    rw [bendOp_apply_revAppend, reindexFinCLM_apply, cupAdjCLM_apply, hskip_idx i j]
    simp only [Function.comp_apply, hcast, hsucc, revAppend_castAdd, Fin.rev_rev,
      inner_single_one, cupAdjCLM_apply, bendOp_apply_revAppend, ContinuousLinearMap.id_apply,
      single_one_apply]
    by_cases hij : i p.castSucc = i p.succ
    · simp only [hij, ↓reduceIte]
    · have hne : i p.succ ≠ i p.castSucc := Ne.symm hij; simp only [hij, hne, ↓reduceIte]
  rwa [hbend]

/-- Every color-matched adjacent cap operator lies in `tlHomSpace`. -/
theorem capAdjCLM_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    capAdjCLM N p ∈ tlHomSpace N inv (c ∘ skipAdj p) c := by
  rw [← adjoint_cupAdjCLM]; exact adjoint_mem_tlHomSpace N hinv (cupAdjCLM_mem_tlHomSpace N hinv hc)

/-! ### Section 2: Through-Strand Count, Innermost Cap/Cup, Rigidity, and Factorization -/

/-- The number of through-strands of a partition `π` of `Fin (k + ℓ)`, i.e., blocks meeting both
the left side `{0, ..., k - 1}` and the right side `{k, ..., k + ℓ - 1}`. -/
noncomputable def throughCount (k ℓ : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) : ℕ :=
  (π.parts.filter fun B ↦ (∃ a ∈ B, a.val < k) ∧ (∃ b ∈ B, k ≤ b.val)).card

theorem throughCount_def (k ℓ : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) :
    throughCount k ℓ π =
      (π.parts.filter fun B ↦ (∃ a ∈ B, a.val < k) ∧ (∃ b ∈ B, k ≤ b.val)).card := by
  simp [throughCount]

private theorem throughCount_eq_card_left {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing) :
    throughCount k ℓ π =
      (Finset.univ.filter fun a : Fin k ↦ k ≤ (partner π hπ (Fin.castAdd ℓ a)).val).card := by
  rw [throughCount_def]; symm
  refine Finset.card_bij
    (fun a _ ↦ ({Fin.castAdd ℓ a, partner π hπ (Fin.castAdd ℓ a)} : Finset (Fin (k + ℓ))))
    ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter] at ha ⊢
    exact ⟨partner_mem_parts hπ (Fin.castAdd ℓ a),
      ⟨Fin.castAdd ℓ a, Finset.mem_insert_self _ _, by simp⟩,
      ⟨partner π hπ (Fin.castAdd ℓ a), by simp, ha.2⟩⟩
  · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_filter] at ha₁ ha₂
    have hmem : Fin.castAdd ℓ a₁ ∈
        ({Fin.castAdd ℓ a₂, partner π hπ (Fin.castAdd ℓ a₂)} : Finset (Fin (k + ℓ))) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Fin.castAdd_injective k ℓ h
    · exfalso; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv; omega
  · intro B hB; rw [Finset.mem_filter] at hB
    rcases hB with ⟨hBp, ⟨a, haB, hak⟩, ⟨b, hbB, hbk⟩⟩
    have hcard := (Finpartition.isPairing_iff.mp hπ) B hBp
    have hab : a ≠ b := fun h ↦ by subst h; omega
    have hBeq : B = {a, b} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, Finset.card_pair hab])
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpart : partner π hπ a = b := partner_eq_of_mem_parts hπ (hBeq ▸ hBp)
    let a' : Fin k := ⟨a.val, hak⟩; have ha_eq : Fin.castAdd ℓ a' = a := Fin.ext rfl
    exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha_eq, hpart]; exact hbk⟩,
      by rw [ha_eq, hpart, hBeq]⟩

private theorem throughCount_eq_card_right {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing) :
    throughCount k ℓ π =
      (Finset.univ.filter fun b : Fin ℓ ↦ (partner π hπ (Fin.natAdd k b)).val < k).card := by
  rw [throughCount_eq_card_left hπ]
  refine Finset.card_bij
    (fun a ha ↦ ⟨(partner π hπ (Fin.castAdd ℓ a)).val - k,
      by have := (Finset.mem_filter.mp ha).2; omega⟩)
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun b hb ↦ ?_)
  · rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have hnat : Fin.natAdd k ⟨(partner π hπ (Fin.castAdd ℓ a)).val - k, by omega⟩ =
        partner π hπ (Fin.castAdd ℓ a) := Fin.ext (by simp; omega)
    rw [hnat, partner_involutive hπ]; simp
  · rw [Finset.mem_filter] at ha₁ ha₂; have hv := congrArg Fin.val heq; dsimp only at hv
    exact Fin.castAdd_injective k ℓ ((partner_involutive hπ).injective (Fin.ext (by omega)))
  · rw [Finset.mem_filter] at hb
    let a : Fin k := ⟨(partner π hπ (Fin.natAdd k b)).val, hb.2⟩
    have ha_eq : Fin.castAdd ℓ a = partner π hπ (Fin.natAdd k b) := Fin.ext rfl
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ha_eq, partner_involutive hπ]; simp⟩, Fin.ext ?_⟩
    simp only [ha_eq]; rw [partner_involutive hπ, Fin.val_natAdd, add_tsub_cancel_left]

/-- The number of through-strands of a pairing is at most the left strand count `k`. -/
theorem throughCount_le_left {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing) :
    throughCount k ℓ π ≤ k := by
  rw [throughCount_eq_card_left hπ]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- The number of through-strands of a pairing is at most the right strand count `ℓ`. -/
theorem throughCount_le_right {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing) :
    throughCount k ℓ π ≤ ℓ := by
  rw [throughCount_eq_card_right hπ]; exact (Finset.card_filter_le _ _).trans (by simp)

private theorem throughCount_revPairing {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing) :
    throughCount ℓ k (revPairing π hπ) = throughCount k ℓ π := by
  have hp' : (revPairing π hπ).IsPairing := isPairing_mkPairingOfInv _ _
  have hpart : ∀ a : Fin ℓ, partner (revPairing π hπ) hp' (Fin.castAdd k a) =
      (adjIndexEquiv k ℓ).symm (partner π hπ (Fin.natAdd k a.rev)) := fun a ↦ by
    have hmem : {Fin.castAdd k a, revFun π hπ (Fin.castAdd k a)} ∈ (revPairing π hπ).parts :=
      (pair_mem_parts_mkPairingOfInv (revFun_involutive π hπ) (revFun_ne π hπ)).mpr rfl
    simpa [revFun, adjIndexEquiv_castAdd] using partner_eq_of_mem_parts hp' hmem
  rw [throughCount_eq_card_left hp', throughCount_eq_card_right hπ]
  refine Finset.card_bij (fun a _ ↦ a.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
  · intro a ha; rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have hv := ha.2; rw [hpart] at hv
    simp only [adjIndexEquiv, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev] at hv; omega
  · intro b hb; rw [Finset.mem_filter] at hb
    refine ⟨b.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev b⟩
    rw [hpart, Fin.rev_rev]
    simp only [adjIndexEquiv, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev]
    have := hb.2; omega

/-- If a pairing of `Fin (k + ℓ)` has fewer than `ℓ` through-strands, then `2 ≤ ℓ`. -/
theorem two_le_right_of_throughCount_lt {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing)
    (hlt : throughCount k ℓ π < ℓ) : 2 ≤ ℓ := by
  rw [throughCount_eq_card_right hπ] at hlt
  have hne : ∃ b : Fin ℓ, k ≤ (partner π hπ (Fin.natAdd k b)).val := by
    by_contra hall; push Not at hall
    have hcard : (Finset.univ.filter fun b : Fin ℓ ↦
        (partner π hπ (Fin.natAdd k b)).val < k).card = ℓ := by
      rw [Finset.filter_true_of_mem (fun b _ ↦ hall b)]; simp
    omega
  rcases hne with ⟨b, hb⟩
  let b' : Fin ℓ := ⟨(partner π hπ (Fin.natAdd k b)).val - k, by omega⟩
  have hne' : b' ≠ b := fun h ↦ partner_ne hπ (Fin.natAdd k b) (Fin.ext (by
    have hv := congrArg Fin.val h; simp only [b', Fin.val_natAdd] at hv ⊢; omega))
  omega

/-- If a pairing of `Fin (k + ℓ)` has fewer than `k` through-strands, then `2 ≤ k`. -/
theorem two_le_left_of_throughCount_lt {k ℓ : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))} (hπ : π.IsPairing)
    (hlt : throughCount k ℓ π < k) : 2 ≤ k := by
  have hp' : (revPairing π hπ).IsPairing := isPairing_mkPairingOfInv _ _
  exact two_le_right_of_throughCount_lt hp' (by rwa [throughCount_revPairing hπ])

private theorem capAdjCLM_single (N : ℕ) {m : ℕ} (p : Fin (m + 1)) (j : Fin (m + 2) → Fin N) :
    capAdjCLM N p (EuclideanSpace.single j (1 : ℂ)) =
      if j p.castSucc = j p.succ then EuclideanSpace.single (j ∘ skipAdj p) (1 : ℂ) else 0 := by
  ext j'; rw [capAdjCLM_apply]
  by_cases hj : j p.castSucc = j p.succ
  · simp only [hj, ↓reduceIte, single_one_apply]
    by_cases hj' : j' = j ∘ skipAdj p
    · subst hj'
      have huniq : ∀ r : Fin N, (if extendAdj p (j ∘ skipAdj p) r = j then (1 : ℂ) else 0) =
          if r = j p.castSucc then 1 else 0 := fun r ↦ by
        by_cases hr : r = j p.castSucc; · subst hr; simp [extendAdj_eq_self p hj]
        · have hne : extendAdj p (j ∘ skipAdj p) r ≠ j :=
            fun h ↦ hr (by have := congrFun h p.castSucc; simpa using this)
          simp [hr, hne]
      simp [huniq]
    · simp only [hj', ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [show extendAdj p j' r ≠ j from fun h ↦ hj' (by rw [← h, extendAdj_comp_skipAdj])]
  · simp only [hj, ↓reduceIte, PiLp.zero_apply, single_one_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [show extendAdj p j' r ≠ j from
      fun h ↦ hj (by rw [← h, extendAdj_castSucc, extendAdj_succ])]

private theorem exists_adj_right_block {k m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))}
    (hnc : π.IsNoncrossing) (hp : π.IsPairing)
    (hlt : throughCount k (m + 2) π < m + 2) :
    ∃ p : Fin (m + 1), partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ := by
  set f := partner π hp with hf_def
  have hf_inv : Function.Involutive f := partner_involutive hp
  have hf_ne : ∀ x, f x ≠ x := partner_ne hp
  have hnc_f : ∀ a b, a < b → b < f a → a < f b ∧ f b < f a := (isNoncrossing_iff_partner hp).mp hnc
  let S : Finset (Fin (m + 2)) :=
    Finset.univ.filter fun a : Fin (m + 2) ↦ Fin.natAdd k a < f (Fin.natAdd k a)
  have hS_ne : S.Nonempty := by
    rw [throughCount_eq_card_right hp, ← hf_def] at hlt
    have ⟨r, hr⟩ : ∃ r : Fin (m + 2), k ≤ (f (Fin.natAdd k r)).val := by
      by_contra hall; push Not at hall
      have hcard : (Finset.univ.filter fun b : Fin (m + 2) ↦
          (f (Fin.natAdd k b)).val < k).card = m + 2 := by
        rw [Finset.filter_true_of_mem (fun b _ ↦ hall b)]; simp
      omega
    let r' : Fin (m + 2) := ⟨(f (Fin.natAdd k r)).val - k, by omega⟩
    have hr'_eq : f (Fin.natAdd k r) = Fin.natAdd k r' := Fin.ext (by simp [r']; omega)
    have hfr' : f (Fin.natAdd k r') = Fin.natAdd k r := by rw [← hr'_eq, hf_inv]
    rcases lt_or_gt_of_ne (fun h : r' = r ↦ hf_ne (Fin.natAdd k r) (by rw [hr'_eq, h])) with
      hlt' | hgt'
    · exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hfr']; exact Fin.lt_def.mpr (by simp [Fin.val_natAdd]; omega)⟩⟩
    · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hr'_eq]; exact Fin.lt_def.mpr (by simp [Fin.val_natAdd]; omega)⟩⟩
  rcases Finset.exists_min_image S
      (fun a : Fin (m + 2) ↦ (f (Fin.natAdd k a)).val - (Fin.natAdd k a).val) hS_ne with
    ⟨a, haS, hmin⟩
  have ha_lt : Fin.natAdd k a < f (Fin.natAdd k a) := (Finset.mem_filter.mp haS).2
  have hfa_ge : k ≤ (f (Fin.natAdd k a)).val := by
    have : k + a.val < (f (Fin.natAdd k a)).val := ha_lt; omega
  let b : Fin (m + 2) := ⟨(f (Fin.natAdd k a)).val - k, by omega⟩
  have hfa_eq : f (Fin.natAdd k a) = Fin.natAdd k b := Fin.ext (by simp [b]; omega)
  have hab : a.val < b.val := by
    have : (Fin.natAdd k a).val < (Fin.natAdd k b).val := hfa_eq ▸ ha_lt
    simp only [Fin.val_natAdd] at this; omega
  have hadj_val : b.val = a.val + 1 := by
    by_contra hne
    let x : Fin (m + 2) := ⟨a.val + 1, by omega⟩
    have ⟨hfx1, hfx2⟩ := hnc_f (Fin.natAdd k a) (Fin.natAdd k x)
      (Fin.lt_def.mpr (by simp [x])) (by rw [hfa_eq]; exact Fin.lt_def.mpr (by simp [x]; omega))
    rw [hfa_eq] at hfx2
    have hfx_ge : k ≤ (f (Fin.natAdd k x)).val := by
      have : k + a.val < (f (Fin.natAdd k x)).val := hfx1; omega
    let y : Fin (m + 2) := ⟨(f (Fin.natAdd k x)).val - k, by omega⟩
    have hfx_eq : f (Fin.natAdd k x) = Fin.natAdd k y := Fin.ext (by simp [y]; omega)
    have hfy_eq : f (Fin.natAdd k y) = Fin.natAdd k x := by rw [← hfx_eq, hf_inv]
    have h1 : (Fin.natAdd k a).val < (Fin.natAdd k y).val := hfx_eq ▸ hfx1
    have h2 : (Fin.natAdd k y).val < (Fin.natAdd k b).val := hfx_eq ▸ hfx2
    simp only [Fin.val_natAdd] at h1 h2
    rcases lt_or_gt_of_ne (fun h : y = x ↦ hf_ne (Fin.natAdd k x) (by rw [hfx_eq, h])) with
      hyx | hxy
    · have hle := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hfy_eq]; exact Fin.lt_def.mpr (by simp [Fin.val_natAdd]; omega)⟩)
      rw [hfy_eq, hfa_eq] at hle; simp only [Fin.val_natAdd, x] at hle; omega
    · have hle := hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hfx_eq]; exact Fin.lt_def.mpr (by simp [Fin.val_natAdd]; omega)⟩)
      rw [hfx_eq, hfa_eq] at hle; simp only [Fin.val_natAdd, x] at hle; omega
  exact ⟨⟨a.val, by omega⟩, by
    rw [show (⟨a.val, by omega⟩ : Fin (m + 1)).castSucc = a from Fin.ext rfl,
      show (⟨a.val, by omega⟩ : Fin (m + 1)).succ = b from Fin.ext (by simp [hadj_val]), hfa_eq]⟩

private def deleteAdjQ (k : ℕ) {m : ℕ} (p : Fin (m + 1)) : Fin ((k + m) + 1) :=
  ⟨k + p.val, by omega⟩

private theorem deleteAdjQ_castSucc (k : ℕ) {m : ℕ} (p : Fin (m + 1)) :
    (deleteAdjQ k p).castSucc = Fin.natAdd k p.castSucc := Fin.ext (by simp [deleteAdjQ])

private theorem deleteAdjQ_succ (k : ℕ) {m : ℕ} (p : Fin (m + 1)) :
    (deleteAdjQ k p).succ = Fin.natAdd k p.succ := Fin.ext (by simp [deleteAdjQ]; omega)

private theorem skipAdj_deleteAdjQ_castAdd (k : ℕ) {m : ℕ} (p : Fin (m + 1)) (t : Fin k) :
    skipAdj (deleteAdjQ k p) (Fin.castAdd m t) = Fin.castAdd (m + 2) t :=
  Fin.ext (by simp [val_skipAdj, deleteAdjQ]; omega)

private theorem skipAdj_deleteAdjQ_natAdd (k : ℕ) {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    skipAdj (deleteAdjQ k p) (Fin.natAdd k t) = Fin.natAdd k (skipAdj p t) :=
  Fin.ext (by simp only [val_skipAdj, Fin.val_natAdd, deleteAdjQ]; split_ifs <;> omega)

private noncomputable def deleteAdjFun {k m : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))) (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ)
    (t : Fin (k + m)) : Fin (k + m) :=
  unskipAdj (deleteAdjQ k p) (partner π hp (skipAdj (deleteAdjQ k p) t))
    (fun h ↦ by
      have h1 := congrArg (partner π hp) h
      rw [partner_involutive hp, deleteAdjQ_castSucc, hfp, ← deleteAdjQ_succ] at h1
      exact skipAdj_ne_succ (deleteAdjQ k p) t h1)
    (fun h ↦ by
      have h1 := congrArg (partner π hp) h
      have hfp' : partner π hp (Fin.natAdd k p.succ) = Fin.natAdd k p.castSucc := by
        rw [← hfp, partner_involutive hp]
      rw [partner_involutive hp, deleteAdjQ_succ, hfp', ← deleteAdjQ_castSucc] at h1
      exact skipAdj_ne_castSucc (deleteAdjQ k p) t h1)

private theorem skipAdj_deleteAdjFun {k m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))} (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ)
    (t : Fin (k + m)) :
    skipAdj (deleteAdjQ k p) (deleteAdjFun π hp p hfp t) =
      partner π hp (skipAdj (deleteAdjQ k p) t) :=
  skipAdj_unskipAdj (deleteAdjQ k p) _ _ _

private theorem deleteAdjFun_involutive {k m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))} (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ) :
    Function.Involutive (deleteAdjFun π hp p hfp) := fun t ↦
  (strictMono_skipAdj (deleteAdjQ k p)).injective
    (by rw [skipAdj_deleteAdjFun, skipAdj_deleteAdjFun, partner_involutive hp])

private theorem deleteAdjFun_ne {k m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))} (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ)
    (t : Fin (k + m)) : deleteAdjFun π hp p hfp t ≠ t := fun h ↦
  partner_ne hp (skipAdj (deleteAdjQ k p) t) (by rw [← skipAdj_deleteAdjFun hp p hfp, h])

private noncomputable def deleteAdjPairing {k m : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))) (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ) :
    Finpartition (Finset.univ : Finset (Fin (k + m))) :=
  mkPairingOfInv (deleteAdjFun π hp p hfp)
    (deleteAdjFun_involutive hp p hfp) (deleteAdjFun_ne hp p hfp)

private theorem deleteAdjPairing_mem_invPairings {α : Type*} {inv : α → α}
    {k m : ℕ} {c : Fin k → α} {c' : Fin (m + 2) → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (p : Fin (m + 1))
    (hfp : partner π (isPairing_of_mem_invPairings hπ) (Fin.natAdd k p.castSucc) =
      Fin.natAdd k p.succ) :
    deleteAdjPairing π (isPairing_of_mem_invPairings hπ) p hfp ∈
      invPairings inv (invRevAppend inv c (c' ∘ skipAdj p)) := by
  rcases mem_invPairings_iff_all.mp hπ with ⟨hnc, hp, hcol⟩
  rw [mem_invPairings_iff_all]; refine ⟨?_, isPairing_mkPairingOfInv _ _, ?_⟩
  · rw [deleteAdjPairing, isNoncrossing_mkPairingOfInv_iff]; intro u v huv hvfu
    have ⟨hr1, hr2⟩ := (isNoncrossing_iff_partner hp).mp hnc _ _
      (strictMono_skipAdj (deleteAdjQ k p) huv)
      (by rw [← skipAdj_deleteAdjFun hp p hfp]; exact strictMono_skipAdj (deleteAdjQ k p) hvfu)
    rw [← skipAdj_deleteAdjFun hp p hfp] at hr1
    rw [← skipAdj_deleteAdjFun hp p hfp, ← skipAdj_deleteAdjFun hp p hfp] at hr2
    exact ⟨(strictMono_skipAdj (deleteAdjQ k p)).lt_iff_lt.mp hr1,
      (strictMono_skipAdj (deleteAdjQ k p)).lt_iff_lt.mp hr2⟩
  · intro u v huv; rw [deleteAdjPairing, pair_mem_parts_mkPairingOfInv] at huv; subst huv
    have hcol_skip : ∀ z : Fin (k + m),
        invRevAppend inv c (c' ∘ skipAdj p) z =
          invRevAppend inv c c' (skipAdj (deleteAdjQ k p) z) := fun z ↦
      Fin.addCases (fun _ ↦ by rw [skipAdj_deleteAdjQ_castAdd, invRevAppend_castAdd,
          invRevAppend_castAdd])
        (fun _ ↦ by rw [skipAdj_deleteAdjQ_natAdd, invRevAppend_natAdd, invRevAppend_natAdd]; rfl) z
    rw [hcol_skip u, hcol_skip _, skipAdj_deleteAdjFun]
    exact hcol (partner_mem_parts hp (skipAdj (deleteAdjQ k p) u))

private theorem throughCount_deleteAdjPairing {k m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))} (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ) :
    throughCount k m (deleteAdjPairing π hp p hfp) = throughCount k (m + 2) π := by
  have hp' : (deleteAdjPairing π hp p hfp).IsPairing := isPairing_mkPairingOfInv _ _
  rw [throughCount_eq_card_left hp', throughCount_eq_card_left hp]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hpart' : partner (deleteAdjPairing π hp p hfp) hp' (Fin.castAdd m t) =
      deleteAdjFun π hp p hfp (Fin.castAdd m t) :=
    partner_eq_of_mem_parts hp' ((pair_mem_parts_mkPairingOfInv
      (deleteAdjFun_involutive hp p hfp) (deleteAdjFun_ne hp p hfp)).mpr rfl)
  rw [hpart']
  have hval := congrArg Fin.val (skipAdj_deleteAdjFun hp p hfp (Fin.castAdd m t))
  rw [skipAdj_deleteAdjQ_castAdd] at hval
  simp only [val_skipAdj, deleteAdjQ] at hval; split_ifs at hval <;> omega

private theorem diagramOp_deleteAdjPairing (N : ℕ) {k m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))} (hp : π.IsPairing)
    (p : Fin (m + 1)) (hfp : partner π hp (Fin.natAdd k p.castSucc) = Fin.natAdd k p.succ) :
    diagramOp N π = (diagramOp N (deleteAdjPairing π hp p hfp)).comp (capAdjCLM N p) := by
  apply eq_of_bendOp_revAppend_eq N; intro i j
  rw [bendOp_diagramOp, invPartVec_apply, bendOp_apply_revAppend,
    ContinuousLinearMap.comp_apply, capAdjCLM_single]
  have hfq_cast : partner π hp (deleteAdjQ k p).castSucc = (deleteAdjQ k p).succ := by
    rw [deleteAdjQ_castSucc, deleteAdjQ_succ, hfp]
  have hfq_succ : partner π hp (deleteAdjQ k p).succ = (deleteAdjQ k p).castSucc := by
    rw [← hfq_cast, partner_involutive hp]
  have hrev_skip : ∀ z : Fin (k + m),
      revAppend i (j ∘ skipAdj p) z = revAppend i j (skipAdj (deleteAdjQ k p) z) := fun z ↦
    Fin.addCases (fun _ ↦ by rw [skipAdj_deleteAdjQ_castAdd, revAppend_castAdd, revAppend_castAdd])
      (fun _ ↦ by rw [skipAdj_deleteAdjQ_natAdd, revAppend_natAdd, revAppend_natAdd]; rfl) z
  classical
  rw [Setoid.kroneckerDelta_def, toSetoid_le_ker_iff_partner hp]
  by_cases hj : j p.castSucc = j p.succ
  · simp only [hj, ↓reduceIte]
    rw [diagramOp_matrix_entry, Setoid.kroneckerDelta_def,
      deleteAdjPairing, toSetoid_le_ker_mkPairingOfInv]
    have hiff :
        (∀ x : Fin (k + (m + 2)), revAppend i j (partner π hp x) = revAppend i j x) ↔
        (∀ z : Fin (k + m), revAppend i (j ∘ skipAdj p) (deleteAdjFun π hp p hfp z) =
          revAppend i (j ∘ skipAdj p) z) := by
      refine ⟨fun h z ↦ by rw [hrev_skip, hrev_skip, skipAdj_deleteAdjFun]; exact h _,
        fun h x ↦ ?_⟩
      by_cases hx1 : x = (deleteAdjQ k p).castSucc
      · subst hx1; rw [hfq_cast, deleteAdjQ_castSucc, deleteAdjQ_succ,
          revAppend_natAdd, revAppend_natAdd, hj]
      by_cases hx2 : x = (deleteAdjQ k p).succ
      · subst hx2; rw [hfq_succ, deleteAdjQ_castSucc, deleteAdjQ_succ,
          revAppend_natAdd, revAppend_natAdd, hj]
      rw [← skipAdj_unskipAdj (deleteAdjQ k p) x hx1 hx2, ← skipAdj_deleteAdjFun hp p hfp,
        ← hrev_skip, ← hrev_skip]; exact h _
    exact ite_eq_ite_of_iff hiff (1 : ℂ) 0
  · simp only [hj, ↓reduceIte, map_zero, inner_zero_right]
    have hnot : ¬ ∀ x : Fin (k + (m + 2)), revAppend i j (partner π hp x) = revAppend i j x :=
      fun h ↦ hj (by
        have hq := h (deleteAdjQ k p).castSucc
        rw [hfq_cast, deleteAdjQ_castSucc, deleteAdjQ_succ,
          revAppend_natAdd, revAppend_natAdd] at hq
        exact hq.symm)
    simp only [eq_false hnot, ↓reduceIte]

private theorem exists_innermost_right_cap_aux (N : ℕ) {α : Type*} {inv : α → α}
    {k m : ℕ} {c : Fin k → α} {c' : Fin (m + 2) → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hlt : throughCount k (m + 2) π < m + 2) :
    ∃ (p : Fin (m + 1)), c' p.castSucc = inv (c' p.succ) ∧
      ∃ (π' : Finpartition (Finset.univ : Finset (Fin (k + m)))),
        π' ∈ invPairings inv (invRevAppend inv c (c' ∘ skipAdj p)) ∧
        throughCount k m π' = throughCount k (m + 2) π ∧
        diagramOp N π = (diagramOp N π').comp (capAdjCLM N p) := by
  rcases mem_invPairings_iff_all.mp hπ with ⟨hnc, hp, hcol⟩
  rcases exists_adj_right_block hnc hp hlt with ⟨p, hfp⟩
  have hc_match : c' p.castSucc = inv (c' p.succ) := by
    have hpart := hcol (partner_mem_parts hp (Fin.natAdd k p.castSucc))
    rwa [hfp, invRevAppend_natAdd, invRevAppend_natAdd] at hpart
  exact ⟨p, hc_match, deleteAdjPairing π hp p hfp,
    deleteAdjPairing_mem_invPairings hπ p hfp,
    throughCount_deleteAdjPairing hp p hfp,
    diagramOp_deleteAdjPairing N hp p hfp⟩

/-- If a colored noncrossing pairing on `Fin (k + (m + 2))` has fewer than `m + 2` through-strands,
it factors on the right through a color-matched adjacent cap `capAdjCLM N p`. -/
theorem exists_innermost_right_cap (N : ℕ) {α : Type*} {inv : α → α}
    {k m : ℕ} {c : Fin k → α} {c' : Fin (m + 2) → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + (m + 2))))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hlt : throughCount k (m + 2) π < m + 2) :
    ∃ (p : Fin (m + 1)), c' p.castSucc = inv (c' p.succ) ∧
      ∃ (π' : Finpartition (Finset.univ : Finset (Fin (k + m)))),
        π' ∈ invPairings inv (invRevAppend inv c (c' ∘ skipAdj p)) ∧
        diagramOp N π = (diagramOp N π').comp (capAdjCLM N p) := by
  rcases exists_innermost_right_cap_aux N hπ hlt with ⟨p, hc, π', hπ', -, hdiag⟩
  exact ⟨p, hc, π', hπ', hdiag⟩

private theorem exists_innermost_left_cup_aux (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m ℓ : ℕ} {c : Fin (m + 2) → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin ((m + 2) + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hlt : throughCount (m + 2) ℓ π < m + 2) :
    ∃ (p : Fin (m + 1)), c p.castSucc = inv (c p.succ) ∧
      ∃ (π' : Finpartition (Finset.univ : Finset (Fin (m + ℓ)))),
        π' ∈ invPairings inv (invRevAppend inv (c ∘ skipAdj p) c') ∧
        throughCount m ℓ π' = throughCount (m + 2) ℓ π ∧
        diagramOp N π = (cupAdjCLM N p).comp (diagramOp N π') := by
  have hp := isPairing_of_mem_invPairings hπ
  have hlt_adj : throughCount ℓ (m + 2) (revPairing π hp) < m + 2 := by
    rw [throughCount_revPairing hp]; exact hlt
  rcases exists_innermost_right_cap_aux N (revPairing_mem_invPairings hinv hπ) hlt_adj with
    ⟨p, hc, σ', hσ', htc_σ, hdiag_adj⟩
  have hσ'_p := isPairing_of_mem_invPairings hσ'
  refine ⟨p, hc, revPairing σ' hσ'_p, revPairing_mem_invPairings hinv hσ',
    by rw [throughCount_revPairing hσ'_p, htc_σ, throughCount_revPairing hp], ?_⟩
  have h1 := congrArg ContinuousLinearMap.adjoint hdiag_adj
  rw [← adjoint_diagramOp_eq N hp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_comp, adjoint_capAdjCLM, adjoint_diagramOp_eq N hσ'_p] at h1
  exact h1

/-- If a colored noncrossing pairing on `Fin ((m + 2) + ℓ)` has fewer than `m + 2` through-strands,
it factors on the left through a color-matched adjacent cup `cupAdjCLM N p`. -/
theorem exists_innermost_left_cup (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m ℓ : ℕ} {c : Fin (m + 2) → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin ((m + 2) + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hlt : throughCount (m + 2) ℓ π < m + 2) :
    ∃ (p : Fin (m + 1)), c p.castSucc = inv (c p.succ) ∧
      ∃ (π' : Finpartition (Finset.univ : Finset (Fin (m + ℓ)))),
        π' ∈ invPairings inv (invRevAppend inv (c ∘ skipAdj p) c') ∧
        diagramOp N π = (cupAdjCLM N p).comp (diagramOp N π') := by
  rcases exists_innermost_left_cup_aux N hinv hπ hlt with ⟨p, hc, π', hπ', -, hdiag⟩
  exact ⟨p, hc, π', hπ', hdiag⟩

private theorem strictAnti_fin_eq_rev {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) :
    ∀ a : Fin k, g a = a.rev := by
  have hupper : ∀ n (hn : n < k), (g ⟨n, hn⟩).val + n + 1 ≤ k := fun n ↦ by
    induction n with
    | zero => intro hn; have := (g ⟨0, hn⟩).isLt; omega
    | succ n ih =>
      intro hn; have : (g ⟨n + 1, hn⟩).val < (g ⟨n, by omega⟩).val := hg (by simp [Fin.lt_def])
      have := ih (by omega); omega
  have hlower : ∀ d (hd : d < k), d ≤ (g ⟨k - 1 - d, by omega⟩).val := fun d ↦ by
    induction d with
    | zero => intro _; omega
    | succ d ih =>
      intro hd
      have : (g ⟨k - 1 - d, by omega⟩).val < (g ⟨k - 1 - (d + 1), by omega⟩).val :=
        hg (by simp [Fin.lt_def]; omega)
      have := ih (by omega); omega
  intro a; apply Fin.ext
  have hu := hupper a.val a.isLt; rw [Fin.eta a a.isLt] at hu
  have hl := hlower (k - 1 - a.val) (by omega)
  rw [show (⟨k - 1 - (k - 1 - a.val), by omega⟩ : Fin k) = a from Fin.ext (by simp; omega)] at hl
  simp only [Fin.val_rev]; omega

/-- Full through-strand rigidity for equal lengths: if every strand of a colored noncrossing
pairing on `Fin (k + k)` is a through-strand, then `c = c'` and `diagramOp N π = id`. -/
theorem eq_id_of_throughCount_eq (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c c' : Fin k → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + k)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hfull : throughCount k k π = k) :
    c = c' ∧ diagramOp N π = ContinuousLinearMap.id ℂ _ := by
  rcases mem_invPairings_iff_all.mp hπ with ⟨hnc, hp, hcol⟩
  set f := partner π hp with hf_def
  have hf_inv : Function.Involutive f := partner_involutive hp
  have hnc_f : ∀ a b, a < b → b < f a → a < f b ∧ f b < f a := (isNoncrossing_iff_partner hp).mp hnc
  rw [throughCount_eq_card_left hp, ← hf_def] at hfull
  have hall : ∀ a : Fin k, k ≤ (f (Fin.castAdd k a)).val := by
    have hfilt : (Finset.univ.filter fun a : Fin k ↦ k ≤ (f (Fin.castAdd k a)).val) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hfull]; simp)
    intro a; have ha : a ∈ Finset.univ.filter _ := hfilt.symm ▸ Finset.mem_univ a
    exact (Finset.mem_filter.mp ha).2
  let g : Fin k → Fin k := fun a ↦ ⟨(f (Fin.castAdd k a)).val - k, by omega⟩
  have hfg : ∀ a : Fin k, f (Fin.castAdd k a) = Fin.natAdd k (g a) := fun a ↦
    Fin.ext (by simp [g]; have := hall a; omega)
  have hg_anti : StrictAnti g := fun a₁ a₂ hlt ↦ by
    have ⟨_, hlt2⟩ := hnc_f (Fin.castAdd k a₁) (Fin.castAdd k a₂)
      (Fin.lt_def.mpr hlt) (by rw [hfg]; exact Fin.lt_def.mpr (by simp; omega))
    rw [hfg, hfg] at hlt2; simp only [Fin.lt_def, Fin.val_natAdd] at hlt2
    exact Fin.lt_def.mpr (by omega)
  have hg_eq : ∀ a : Fin k, g a = a.rev := strictAnti_fin_eq_rev hg_anti
  have hf_eq : ∀ x : Fin (k + k), f x = x.rev := fun x ↦
    Fin.addCases (fun a ↦ by rw [hfg, hg_eq]; exact Fin.ext (by simp [Fin.val_rev]; omega))
      (fun b ↦ by
        have h1 := hfg b.rev; rw [hg_eq, Fin.rev_rev] at h1
        have h2 := congrArg f h1; rw [hf_inv] at h2
        rw [← h2]; exact Fin.ext (by simp [Fin.val_rev]; omega)) x
  have hcc' : c = c' := funext fun t ↦ by
    have hpart := hcol (partner_mem_parts hp (Fin.castAdd k t.rev))
    have hrev : f (Fin.castAdd k t.rev) = Fin.natAdd k t := by
      rw [hf_eq]; exact Fin.ext (by simp [Fin.val_rev]; omega)
    rw [← hf_def, hrev, invRevAppend_castAdd, invRevAppend_natAdd, Fin.rev_rev] at hpart
    exact hinv.injective hpart
  have hπ_eq : π = rainbowPairing k := by
    rw [← mkPairingOfInv_partner hp]
    ext B; simp only [mem_parts_mkPairingOfInv, rainbowPairing, ← hf_def, hf_eq]
  exact ⟨hcc', by rw [hπ_eq, diagramOp_rainbowPairing]⟩

/-- Full through-strand rigidity: if `throughCount k ℓ π` equals both `k` and `ℓ`, then `k = ℓ`,
the color words coincide, and `diagramOp N π` is the canonical reindexing isomorphism. -/
theorem eq_of_throughCount_eq_left_right (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} {c : Fin k → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hl : throughCount k ℓ π = k) (hr : throughCount k ℓ π = ℓ) :
    ∃ h : k = ℓ, (∀ t : Fin k, c t = c' (finCongr h t)) ∧
      diagramOp N π = reindexFinCLM N h.symm := by
  have h : k = ℓ := hl.symm.trans hr; subst h
  rcases eq_id_of_throughCount_eq N hinv hπ hl with ⟨rfl, hdiag⟩
  exact ⟨rfl, fun _ ↦ rfl, by simpa using hdiag⟩

/-- Through-strand factorization: every colored Temperley–Lieb diagram operator `diagramOp N π`
factors as `L ∘ R*` through a color word `w` of length `s = throughCount k ℓ π` with
`L ∈ tlHomSpace N inv c w` and `R ∈ tlHomSpace N inv c' w`. -/
theorem exists_through_factorization (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} {c : Fin k → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c')) :
    ∃ (s : ℕ) (w : Fin s → α)
      (L : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N))
      (R : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin ℓ → Fin N)),
      s = throughCount k ℓ π ∧ s ≤ k ∧ s ≤ ℓ ∧
        L ∈ tlHomSpace N inv c w ∧ R ∈ tlHomSpace N inv c' w ∧
        diagramOp N π = L.comp R.adjoint := by
  suffices hmain : ∀ n k ℓ (c : Fin k → α) (c' : Fin ℓ → α)
      (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))),
      k + ℓ = n → π ∈ invPairings inv (invRevAppend inv c c') →
      ∃ (s : ℕ) (w : Fin s → α)
        (L : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N))
        (R : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin ℓ → Fin N)),
        s = throughCount k ℓ π ∧ s ≤ k ∧ s ≤ ℓ ∧
          L ∈ tlHomSpace N inv c w ∧ R ∈ tlHomSpace N inv c' w ∧
          diagramOp N π = L.comp R.adjoint from
    hmain (k + ℓ) k ℓ c c' π rfl hπ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k ℓ c c' π hn hπ
    have hp := isPairing_of_mem_invPairings hπ
    by_cases hltR : throughCount k ℓ π < ℓ
    · have h2 : 2 ≤ ℓ := two_le_right_of_throughCount_lt hp hltR
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
      rcases exists_innermost_right_cap_aux N hπ hltR with ⟨p, hc, π', hπ', htc, hdiag⟩
      rcases ih (k + m) (by omega) k m c (c' ∘ skipAdj p) π' rfl hπ' with
        ⟨s, w, L, R', hs, hsk, hsm, hL, hR', hfact⟩
      refine ⟨s, w, L, (cupAdjCLM N p).comp R', hs.trans htc, hsk, by omega, hL,
        comp_mem_tlHomSpace N hinv (cupAdjCLM_mem_tlHomSpace N hinv hc) hR', ?_⟩
      rw [hdiag, hfact, ContinuousLinearMap.adjoint_comp, adjoint_cupAdjCLM,
        ContinuousLinearMap.comp_assoc]
    · by_cases hltL : throughCount k ℓ π < k
      · have h2 : 2 ≤ k := two_le_left_of_throughCount_lt hp hltL
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rcases exists_innermost_left_cup_aux N hinv hπ hltL with ⟨p, hc, π', hπ', htc, hdiag⟩
        rcases ih (m + ℓ) (by omega) m ℓ (c ∘ skipAdj p) c' π' rfl hπ' with
          ⟨s, w, L', R, hs, hsm, hsℓ, hL', hR, hfact⟩
        refine ⟨s, w, (cupAdjCLM N p).comp L', R, hs.trans htc, by omega, hsℓ,
          comp_mem_tlHomSpace N hinv (cupAdjCLM_mem_tlHomSpace N hinv hc) hL', hR, ?_⟩
        rw [hdiag, hfact, ContinuousLinearMap.comp_assoc]
      · have hl : throughCount k ℓ π = k :=
          le_antisymm (throughCount_le_left hp) (not_lt.mp hltL)
        have hr : throughCount k ℓ π = ℓ :=
          le_antisymm (throughCount_le_right hp) (not_lt.mp hltR)
        have hkl : k = ℓ := hl.symm.trans hr; subst hkl
        rcases eq_id_of_throughCount_eq N hinv hπ hl with ⟨rfl, hdiag⟩
        refine ⟨k, c, ContinuousLinearMap.id ℂ _, ContinuousLinearMap.id ℂ _,
          hl.symm, le_rfl, le_rfl, id_mem_tlHomSpace N hinv c, id_mem_tlHomSpace N hinv c, ?_⟩
        rw [hdiag, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]

private def swapArcNat (m p x : ℕ) : ℕ :=
  if x = m - p then m + 1 - p
  else if x = m + 1 - p then m - p
  else if x = m + 2 + p then m + 3 + p
  else if x = m + 3 + p then m + 2 + p
  else 2 * m + 3 - x

private theorem swapArcNat_involutive {m p x : ℕ} (hp : p < m + 1)
    (hx : x < (m + 2) + (m + 2)) : swapArcNat m p (swapArcNat m p x) = x := by
  dsimp only [swapArcNat]
  by_cases h1 : x = m - p; · simp only [eq_true h1, ↓reduceIte]; split_ifs <;> omega
  by_cases h2 : x = m + 1 - p; · simp only [eq_false h1, eq_true h2, ↓reduceIte]; omega
  by_cases h3 : x = m + 2 + p
  · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte]; split_ifs <;> omega
  by_cases h4 : x = m + 3 + p
  · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte]; split_ifs <;> omega
  simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte]; split_ifs <;> omega

private theorem swapArcNat_noncrossing {m p a b : ℕ} (hp : p < m + 1)
    (hab : a < b) (hba : b < swapArcNat m p a) :
    a < swapArcNat m p b ∧ swapArcNat m p b < swapArcNat m p a := by
  dsimp only [swapArcNat] at hba ⊢
  by_cases ha1 : a = m - p; · simp only [eq_true ha1, ↓reduceIte] at hba; omega
  by_cases ha2 : a = m + 1 - p; · simp only [eq_false ha1, eq_true ha2, ↓reduceIte] at hba; omega
  by_cases ha3 : a = m + 2 + p
  · simp only [eq_false ha1, eq_false ha2, eq_true ha3, ↓reduceIte] at hba; omega
  by_cases ha4 : a = m + 3 + p
  · simp only [eq_false ha1, eq_false ha2, eq_false ha3, eq_true ha4, ↓reduceIte] at hba; omega
  simp only [eq_false ha1, eq_false ha2, eq_false ha3, eq_false ha4, ↓reduceIte] at hba ⊢
  split_ifs <;> omega

private def swapArcFin {m : ℕ} (p : Fin (m + 1)) (x : Fin ((m + 2) + (m + 2))) :
    Fin ((m + 2) + (m + 2)) :=
  ⟨swapArcNat m p.val x.val, by dsimp only [swapArcNat]; split_ifs <;> omega⟩

/-- Every adjacent Temperley–Lieb generator `(cupAdjCLM N p).comp (capAdjCLM N p)` is realized by a
colored noncrossing pairing with strictly fewer than `m + 2` through-strands. -/
theorem cupAdjCLM_comp_capAdjCLM_mem_lowSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    ∃ π ∈ invPairings inv (invRevAppend inv c c),
      throughCount (m + 2) (m + 2) π < m + 2 ∧
      diagramOp N π = (cupAdjCLM N p).comp (capAdjCLM N p) := by
  let L0 : Fin ((m + 2) + (m + 2)) := Fin.castAdd (m + 2) p.succ.rev
  let L1 : Fin ((m + 2) + (m + 2)) := Fin.castAdd (m + 2) p.castSucc.rev
  let R0 : Fin ((m + 2) + (m + 2)) := Fin.natAdd (m + 2) p.castSucc
  let R1 : Fin ((m + 2) + (m + 2)) := Fin.natAdd (m + 2) p.succ
  let f := swapArcFin p
  have hf_L0 : f L0 = L1 := Fin.ext (by simp [f, swapArcFin, swapArcNat, L0, L1])
  have hf_L1 : f L1 = L0 := Fin.ext (by simp [f, swapArcFin, swapArcNat, L0, L1])
  have hf_R0 : f R0 = R1 :=
    Fin.ext (by simp [f, swapArcFin, swapArcNat, R0, R1]; split_ifs <;> omega)
  have hf_R1 : f R1 = R0 :=
    Fin.ext (by simp [f, swapArcFin, swapArcNat, R0, R1]; split_ifs <;> omega)
  have hf_other : ∀ x, x ≠ L0 → x ≠ L1 → x ≠ R0 → x ≠ R1 → f x = x.rev := fun x h1 h2 h3 h4 ↦
    Fin.ext (by
      have : x.val ≠ m - p.val := fun h ↦ h1 (Fin.ext (by simp [L0, Fin.val_rev]; omega))
      have : x.val ≠ m + 1 - p.val := fun h ↦ h2 (Fin.ext (by simp [L1, Fin.val_rev]; omega))
      have : x.val ≠ m + 2 + p.val := fun h ↦ h3 (Fin.ext (by simp [R0]; omega))
      have : x.val ≠ m + 3 + p.val := fun h ↦ h4 (Fin.ext (by simp [R1]; omega))
      simp only [f, swapArcFin, swapArcNat, Fin.val_rev]; split_ifs <;> omega)
  have hf_inv : Function.Involutive f := fun x ↦ Fin.ext (swapArcNat_involutive p.isLt x.isLt)
  have hf_ne : ∀ x, f x ≠ x := fun x h ↦ by
    have hv := congrArg Fin.val h; simp only [f, swapArcFin,
      swapArcNat] at hv; split_ifs at hv <;> omega
  let π := mkPairingOfInv f hf_inv hf_ne
  have hp : π.IsPairing := isPairing_mkPairingOfInv hf_inv hf_ne
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [mem_invPairings_iff_all]; refine ⟨?_, hp, ?_⟩
    · rw [isNoncrossing_mkPairingOfInv_iff]
      exact fun a b hab hbfa ↦ swapArcNat_noncrossing p.isLt hab hbfa
    · intro a b hab; rw [pair_mem_parts_mkPairingOfInv] at hab; subst hab
      by_cases h1 : a = L0
      · rw [h1, hf_L0]; simp only [L0, L1, invRevAppend_castAdd, Fin.rev_rev, hc]; rw [hinv]
      by_cases h2 : a = L1
      · rw [h2, hf_L1]; simp only [L0, L1, invRevAppend_castAdd, Fin.rev_rev, hc]
      by_cases h3 : a = R0; · rw [h3, hf_R0]; simp only [R0, R1, invRevAppend_natAdd, hc]
      by_cases h4 : a = R1; · rw [h4, hf_R1]; simp only [R0, R1, invRevAppend_natAdd, hc]; rw [hinv]
      rw [hf_other a h1 h2 h3 h4]
      exact Fin.addCases
        (fun _ ↦ by rw [rev_castAdd_self, invRevAppend_castAdd, invRevAppend_natAdd])
        (fun _ ↦ by rw [rev_natAdd_self, invRevAppend_natAdd, invRevAppend_castAdd,
          Fin.rev_rev, hinv]) a
  · rw [throughCount_eq_card_right hp]
    have hnot : p.castSucc ∉ Finset.univ.filter
        (fun b : Fin (m + 2) ↦ (partner π hp (Fin.natAdd (m + 2) b)).val < m + 2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hpart : partner π hp R0 = R1 :=
        partner_eq_of_mem_parts hp ((pair_mem_parts_mkPairingOfInv _ _).mpr hf_R0.symm)
      change m + 2 ≤ (partner π hp R0).val; rw [hpart]; simp only [R1, Fin.val_natAdd]; omega
    exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ hnot (by rw [heq]; exact Finset.mem_univ _)⟩)).trans_eq
      (by simp)
  · apply eq_of_bendOp_revAppend_eq N; intro i j
    rw [bendOp_diagramOp, invPartVec_apply, bendOp_apply_revAppend,
      ContinuousLinearMap.comp_apply, capAdjCLM_single]
    classical
    rw [Setoid.kroneckerDelta_def, toSetoid_le_ker_mkPairingOfInv]
    have hiff :
        (∀ x : Fin ((m + 2) + (m + 2)), revAppend i j (f x) = revAppend i j x) ↔
        (i p.castSucc = i p.succ ∧ j p.castSucc = j p.succ ∧ i ∘ skipAdj p = j ∘ skipAdj p) := by
      refine ⟨fun h ↦ ?_, fun ⟨hi, hj, hskip⟩ x ↦ ?_⟩
      · have hi : i p.castSucc = i p.succ := by
          have h0 := h L0; rwa [hf_L0, revAppend_castAdd, revAppend_castAdd,
            Fin.rev_rev, Fin.rev_rev] at h0
        have hj : j p.castSucc = j p.succ := by
          have h0 := h R0; rw [hf_R0, revAppend_natAdd, revAppend_natAdd] at h0; exact h0.symm
        refine ⟨hi, hj, funext fun t ↦ ?_⟩
        have hx := h (Fin.natAdd (m + 2) (skipAdj p t))
        have h1 : Fin.natAdd (m + 2) (skipAdj p t) ≠ L0 :=
          fun h' ↦ by have := congrArg Fin.val h'; simp [L0] at this; omega
        have h2 : Fin.natAdd (m + 2) (skipAdj p t) ≠ L1 :=
          fun h' ↦ by have := congrArg Fin.val h'; simp [L1] at this; omega
        have h3 : Fin.natAdd (m + 2) (skipAdj p t) ≠ R0 :=
          fun h' ↦ skipAdj_ne_castSucc p t (Fin.natAdd_injective (m + 2) (m + 2) h')
        have h4 : Fin.natAdd (m + 2) (skipAdj p t) ≠ R1 :=
          fun h' ↦ skipAdj_ne_succ p t (Fin.natAdd_injective (m + 2) (m + 2) h')
        rwa [hf_other _ h1 h2 h3 h4, rev_natAdd_self, revAppend_castAdd, revAppend_natAdd,
          Fin.rev_rev] at hx
      · by_cases h1 : x = L0
        · rw [h1, hf_L0]; simp only [L0, L1, revAppend_castAdd, Fin.rev_rev, hi]
        by_cases h2 : x = L1
        · rw [h2, hf_L1]; simp only [L0, L1, revAppend_castAdd, Fin.rev_rev, hi]
        by_cases h3 : x = R0; · rw [h3, hf_R0]; simp only [R0, R1, revAppend_natAdd, hj]
        by_cases h4 : x = R1; · rw [h4, hf_R1]; simp only [R0, R1, revAppend_natAdd, hj]
        rw [hf_other x h1 h2 h3 h4]
        refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) x h1 h2 h3 h4
        · intro h1 h2 _ _
          have ht1 : t.rev ≠ p.castSucc := fun h ↦ h2 (Fin.ext (by
            have := congrArg Fin.val h; simp [L1, Fin.val_rev] at this ⊢; omega))
          have ht2 : t.rev ≠ p.succ := fun h ↦ h1 (Fin.ext (by
            have := congrArg Fin.val h; simp [L0, Fin.val_rev] at this ⊢; omega))
          rw [rev_castAdd_self, revAppend_natAdd, revAppend_castAdd,
            ← skipAdj_unskipAdj p t.rev ht1 ht2]; exact (congrFun hskip _).symm
        · intro _ _ h3 h4
          rw [rev_natAdd_self, revAppend_castAdd, revAppend_natAdd, Fin.rev_rev,
            ← skipAdj_unskipAdj p t (fun h ↦ h3 (by rw [h])) (fun h ↦ h4 (by rw [h]))]
          exact congrFun hskip _
    rw [ite_eq_ite_of_iff (dQ := Classical.dec _) hiff (1 : ℂ) 0]
    by_cases hj : j p.castSucc = j p.succ
    · simp only [hj, ↓reduceIte, inner_single_one, cupAdjCLM_apply, single_one_apply]
      by_cases hi : i p.castSucc = i p.succ
      · by_cases hsk : i ∘ skipAdj p = j ∘ skipAdj p <;> simp [hi, hsk]
      · simp [hi]
    · simp [hj]

end PaperLib.CStarAlgebra
