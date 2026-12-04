module

public import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
public import PaperLib.Combinatorics.PermutationPattern.KrattenthalerInvolution

/-!
# Backelin–West–Xin Prefix-Reversal Bijection and Wilf-Equivalence

Establishes the **Backelin–West–Xin theorem**
(`PatternPerm.isWilfEquivalent_increasingPerm_prefixRevPerm`) under standard Lean axioms: for
every `k > 0` and `l : ℕ`, the increasing pattern
`1 2 ... k` (`PatternPerm.increasingPerm k hk`) is Wilf-equivalent to the prefix-reversal
pattern `1 2 ... l k (k - 1) ... (l + 1)` (`PatternPerm.prefixRevPerm k l hk`) via an explicit
bijection on `Equiv.Perm (Fin n)` that fixes every left-to-right minimum pointwise when `1 ≤ l`.

Given `ω : Equiv.Perm (Fin n)`, the dualized lower-left `l`-increasing-chain relation
`(i, y) ↦ ω.hasLowerLeftIncChain l i y` forms a Ferrers board on `(Fin n)ᵒᵈ × (Fin n)ᵒᵈ` whose
active column set `ω.activeIncChainRegion l` is disjoint from
`PaperLib.Equiv.Perm.leftToRightMinima ω` when `1 ≤ l`. Applying Krattenthaler's Ferrers-board
chain-transpose involution (`FerrersBoard.chainTransposeEquiv`) on `ω.activeIncChainRegion l` and
fixing entries outside it yields an involution `Equiv.Perm.prefixRevTranspose l` that preserves
`PaperLib.Equiv.Perm.leftToRightMinima` pointwise for `1 ≤ l` and exchanges avoidance of
`increasingPerm k hk` with avoidance of `prefixRevPerm k l hk`.

## Main declarations

- `PatternPerm.prefixRevPerm`, `PatternPerm.size_prefixRevPerm`,
  `PatternPerm.val_perm_prefixRevPerm`, `PatternPerm.perm_prefixRevPerm_of_lt`,
  `PatternPerm.perm_prefixRevPerm_of_le`, `PatternPerm.prefixRevPerm_zero_eq`,
  `PatternPerm.prefixRevPerm_zero_right`, `PatternPerm.prefixRevPerm_eq_increasingPerm_of_le`,
  `PatternPerm.perm1_directSum_prefixRevPerm`, `PatternPerm.prefixRevPerm_three_one`,
  `PatternPerm.prefixRevPerm_four_two`: the prefix-reversal pattern family and its basic
  identities.
- `Equiv.Perm.hasLowerLeftIncChain`, `Equiv.Perm.hasLowerLeftIncChain_def`,
  `Equiv.Perm.hasLowerLeftIncChain_iff`, `Equiv.Perm.activeIncChainRegion`,
  `Equiv.Perm.mem_activeIncChainRegion_iff`,
  `Equiv.Perm.disjoint_activeIncChainRegion_leftToRightMinima`,
  `Equiv.Perm.exists_inactive_lowerLeftIncChain`: lower-left increasing chains, active region,
  disjointness from left-to-right minima, and inactive chain extraction.
- `Equiv.Perm.prefixRevTranspose`, `Equiv.Perm.prefixRevTranspose_involutive`,
  `Equiv.Perm.leftToRightMinima_prefixRevTranspose`,
  `Equiv.Perm.prefixRevTranspose_apply_of_mem_leftToRightMinima`,
  `Equiv.Perm.avoidsPattern_prefixRevPerm_prefixRevTranspose_iff`,
  `Equiv.Perm.avoidsPattern_increasingPerm_prefixRevTranspose_iff`: the Backelin–West–Xin
  involution, record preservation, and avoidance duality.
- `Equiv.Perm.avoidsIncreasingEquivPrefixRev`,
  `Equiv.Perm.coe_avoidsIncreasingEquivPrefixRev`,
  `Equiv.Perm.coe_avoidsIncreasingEquivPrefixRev_symm`,
  `Equiv.Perm.leftToRightMinima_avoidsIncreasingEquivPrefixRev`,
  `Equiv.Perm.avoidsIncreasingEquivPrefixRev_apply_of_mem_leftToRightMinima`,
  `Equiv.Perm.card_avoidsPattern_increasingPerm_eq_prefixRevPerm`,
  `PatternPerm.isWilfEquivalent_increasingPerm_prefixRevPerm`: the explicit bijection,
  equinumerosity, and Wilf-equivalence theorem.

## References

* J. Backelin, J. West, and G. Xin, *Wilf-equivalence for singleton classes*, Adv. in Appl.
  Math. 38 (2007), 133–148.
* C. Krattenthaler, *Growth diagrams, increasing and decreasing chains in fillings of Ferrers
  shapes*, Adv. in Appl. Math. 37 (2006), 404–431.
-/

public section

namespace PatternPerm

private def prefixRevFun (k l : ℕ) (i : Fin k) : Fin k :=
  if i.val < l then i else ⟨k - 1 - (i.val - l), by omega⟩

private lemma prefixRevFun_invol (k l : ℕ) :
    Function.Involutive (prefixRevFun k l) := fun i ↦ by
  have hi := i.isLt
  dsimp only [prefixRevFun]
  by_cases h1 : i.val < l
  · simp [h1]
  · simp only [h1, ↓reduceIte, show ¬ k - 1 - (i.val - l) < l by omega]
    ext; dsimp; omega

private def prefixRevEquiv (k l : ℕ) : Equiv.Perm (Fin k) :=
  (prefixRevFun_invol k l).toPerm _

/-- The prefix-reversal pattern `1 2 ... l k (k - 1) ... (l + 1)` of size `k > 0`. -/
def prefixRevPerm (k l : ℕ) (hk : 0 < k) : PatternPerm :=
  ofPerm hk (prefixRevEquiv k l)

@[simp, grind =] theorem size_prefixRevPerm (k l : ℕ) (hk : 0 < k) :
    (prefixRevPerm k l hk).size = k := by rfl

@[simp, grind =] theorem val_perm_prefixRevPerm (k l : ℕ) (hk : 0 < k)
    (i : Fin (prefixRevPerm k l hk).size) :
    ((prefixRevPerm k l hk).perm i).val =
      if i.val < l then i.val else k - 1 - (i.val - l) := by
  change (prefixRevFun k l ⟨i.val, i.isLt⟩).val = _
  dsimp only [prefixRevFun]
  split_ifs <;> rfl

theorem perm_prefixRevPerm_of_lt {k l : ℕ} (hk : 0 < k)
    {i : Fin (prefixRevPerm k l hk).size} (hi : i.val < l) :
    ((prefixRevPerm k l hk).perm i).val = i.val := by
  simp [hi]

theorem perm_prefixRevPerm_of_le {k l : ℕ} (hk : 0 < k)
    {i : Fin (prefixRevPerm k l hk).size} (hi : l ≤ i.val) :
    ((prefixRevPerm k l hk).perm i).val = k - 1 - (i.val - l) := by
  simp [not_lt.mpr hi]

theorem prefixRevPerm_zero_eq {k l : ℕ} (hk : 0 < k) (hl : 1 ≤ l) :
    ((prefixRevPerm k l hk).perm ⟨0, by simpa using hk⟩).val = 0 := by
  simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hl]

@[simp] theorem prefixRevPerm_zero_right (k : ℕ) (hk : 0 < k) :
    prefixRevPerm k 0 hk = decreasingPerm k hk :=
  eq_of_size_eq rfl fun i ↦ by
    have hi := i.isLt
    rw [val_perm_prefixRevPerm, perm_decreasingPerm]
    change (if i.val < 0 then i.val else k - 1 - (i.val - 0)) = i.rev.val
    simp [Fin.rev]; omega

theorem prefixRevPerm_eq_increasingPerm_of_le {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l + 1) :
    prefixRevPerm k l hk = increasingPerm k hk :=
  eq_of_size_eq rfl fun i ↦ by
    have hi : i.val < k := by simpa using i.isLt
    rw [val_perm_prefixRevPerm, perm_increasingPerm]
    change (if i.val < l then i.val else k - 1 - (i.val - l)) = i.val
    split_ifs <;> omega

@[simp] theorem perm1_directSum_prefixRevPerm (k l : ℕ) (hk : 0 < k) :
    perm1.directSum (prefixRevPerm k l hk) =
      prefixRevPerm (k + 1) (l + 1) (Nat.succ_pos k) :=
  eq_of_size_eq (by simp [Nat.add_comm]) fun i ↦ by
    have hi : i.val < 1 + k := by simpa using i.isLt
    rw [val_perm_directSum, val_perm_prefixRevPerm]
    have hcast : (Fin.cast (by simp [Nat.add_comm]) i :
        Fin (prefixRevPerm (k + 1) (l + 1) (Nat.succ_pos k)).size).val = i.val := rfl
    rw [hcast]
    split_ifs with h1 h2 h2
    · have hp1 : (perm1.perm ⟨i.val, h1⟩).val < 1 := (perm1.perm ⟨i.val, h1⟩).isLt
      have hi0 : i.val < 1 := by simpa [size_perm1] using h1
      omega
    · have hi0 : i.val < 1 := by simpa [size_perm1] using h1
      omega
    · rw [val_perm_prefixRevPerm]
      have hi1 : ¬ i.val < 1 := by simpa [size_perm1] using h1
      split_ifs with h3
      · have h3' : i.val - 1 < l := by simpa [size_perm1] using h3
        simp only [size_perm1]
        omega
      · have h3' : ¬ i.val - 1 < l := by simpa [size_perm1] using h3
        simp only [size_perm1]
        omega
    · rw [val_perm_prefixRevPerm]
      have hi1 : ¬ i.val < 1 := by simpa [size_perm1] using h1
      split_ifs with h3
      · have h3' : i.val - 1 < l := by simpa [size_perm1] using h3
        simp only [size_perm1]
        omega
      · have h3' : ¬ i.val - 1 < l := by simpa [size_perm1] using h3
        simp only [size_perm1]
        omega

@[simp] theorem prefixRevPerm_three_one :
    prefixRevPerm 3 1 (by decide) = perm132 := by decide

@[simp] theorem prefixRevPerm_four_two :
    prefixRevPerm 4 2 (by decide) = perm1243 := by decide

end PatternPerm

namespace Equiv.Perm

section BackelinWestXin

/-- Cell `(i, y)` lies above a strictly increasing chain of length `l` strictly to the left of
`i` and strictly below `y` in `ω : Perm (Fin n)`. -/
def hasLowerLeftIncChain (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) (i y : Fin n) : Prop :=
  ∃ g : Fin l ↪o Fin n, (∀ r, g r < i) ∧ StrictMono (fun r ↦ ω (g r)) ∧ ∀ r, ω (g r) < y

theorem hasLowerLeftIncChain_def (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) (i y : Fin n) :
    ω.hasLowerLeftIncChain l i y ↔
      ∃ g : Fin l ↪o Fin n,
        (∀ r, g r < i) ∧ StrictMono (fun r ↦ ω (g r)) ∧ ∀ r, ω (g r) < y :=
  Iff.rfl

theorem hasLowerLeftIncChain_iff (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (i y : Fin n) :
    ω.hasLowerLeftIncChain l i y ↔
      ∃ g : Fin l ↪o Fin n,
        (∀ r, g r < i) ∧ StrictMono (fun r ↦ ω (g r)) ∧ ∀ r, ω (g r) < y :=
  Iff.rfl

private lemma hasLowerLeftIncChain_mono {l n : ℕ} {ω : Perm (Fin n)} {i₁ i₂ y₁ y₂ : Fin n}
    (hi : i₁ ≤ i₂) (hy : y₁ ≤ y₂) (h : ω.hasLowerLeftIncChain l i₁ y₁) :
    ω.hasLowerLeftIncChain l i₂ y₂ := by
  rcases h with ⟨g, hgi, hg, hgy⟩
  exact ⟨g, fun r ↦ (hgi r).trans_le hi, hg, fun r ↦ (hgy r).trans_le hy⟩

/-- The active column set `{i : Fin n | ω.hasLowerLeftIncChain l i (ω i)}`. -/
noncomputable def activeIncChainRegion (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ ω.hasLowerLeftIncChain l i (ω i)

@[simp, grind =] theorem mem_activeIncChainRegion_iff (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (i : Fin n) :
    i ∈ ω.activeIncChainRegion l ↔ ω.hasLowerLeftIncChain l i (ω i) := by
  classical simp [activeIncChainRegion]

/-- For `1 ≤ l`, `ω.activeIncChainRegion l` is disjoint from
`PaperLib.Equiv.Perm.leftToRightMinima ω`. -/
theorem disjoint_activeIncChainRegion_leftToRightMinima {l n : ℕ} (hl : 1 ≤ l)
    (ω : Perm (Fin n)) :
    _root_.Disjoint (ω.activeIncChainRegion l) (PaperLib.Equiv.Perm.leftToRightMinima ω) := by
  rw [Finset.disjoint_left]
  intro i hi hmin
  rcases (mem_activeIncChainRegion_iff l ω i).mp hi with ⟨g, hgi, _, hgy⟩
  exact (PaperLib.Equiv.Perm.mem_leftToRightMinima.mp hmin (g ⟨0, hl⟩)
    (hgi ⟨0, hl⟩)).asymm (hgy ⟨0, hl⟩)

/-- Every cell `(i, y)` in `ω.hasLowerLeftIncChain l` is witnessed by an increasing chain
lying entirely outside `ω.activeIncChainRegion l`. -/
theorem exists_inactive_lowerLeftIncChain {l n : ℕ} (ω : Perm (Fin n)) {i y : Fin n}
    (h : ω.hasLowerLeftIncChain l i y) :
    ∃ g : Fin l ↪o Fin n, (∀ r, g r ∉ ω.activeIncChainRegion l) ∧
      (∀ r, g r < i) ∧ StrictMono (fun r ↦ ω (g r)) ∧ ∀ r, ω (g r) < y := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases h with ⟨g, hgi, hg, hgy⟩
    exact ⟨g, fun r ↦ Fin.elim0 r, hgi, hg, hgy⟩
  · have hex : ∃ m : ℕ, ∃ g : Fin l ↪o Fin n,
        (g ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).val = m ∧
        (∀ r, g r < i) ∧ StrictMono (fun r ↦ ω (g r)) ∧ ∀ r, ω (g r) < y := by
      rcases h with ⟨g, hgi, hg, hgy⟩
      exact ⟨_, g, rfl, hgi, hg, hgy⟩
    obtain ⟨g, hm, hgi, hg, hgy⟩ := Nat.find_spec hex
    refine ⟨g, fun r hr ↦ ?_, hgi, hg, hgy⟩
    rcases (mem_activeIncChainRegion_iff l ω (g r)).mp hr with ⟨g', hg'i, hg'm, hg'y⟩
    have hlt_m : (g' ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).val < Nat.find hex := by
      rw [← hm]
      exact (Fin.lt_def.mp (hg'i _)).trans_le
        (Fin.le_def.mp (g.monotone (Fin.mk_le_mk.mpr (by omega))))
    have hle_yr : ω (g r) ≤ ω (g ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩) :=
      hg.monotone (Fin.mk_le_mk.mpr (by omega))
    exact Nat.find_min hex hlt_m ⟨g', rfl, fun q ↦ (hg'i q).trans (hgi r), hg'm,
      fun q ↦ ((hg'y q).trans_le hle_yr).trans (hgy _)⟩

private noncomputable def activeIncEquiv (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) :
    ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω where
  toFun x := ⟨ω x.1, Finset.mem_image_of_mem ω x.2⟩
  invFun y := ⟨ω.symm y.1, by
    rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
    rwa [← hxy, ω.symm_apply_apply]⟩
  left_inv x := Subtype.ext (ω.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ω.apply_symm_apply y.1)

private noncomputable def replaceActiveInc (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω) : Perm (Fin n) where
  toFun x := if hx : x ∈ ω.activeIncChainRegion l then (f ⟨x, hx⟩).1 else ω x
  invFun y :=
    if hy : y ∈ (ω.activeIncChainRegion l).image ω then (f.symm ⟨y, hy⟩).1 else ω.symm y
  left_inv x := by
    by_cases hx : x ∈ ω.activeIncChainRegion l
    · simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2, Subtype.coe_eta, f.symm_apply_apply]
    · have hωx : ω x ∉ (ω.activeIncChainRegion l).image ω := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩; exact hx (ω.injective heq ▸ ha)
      simp only [hx, ↓reduceDIte, hωx, ω.symm_apply_apply]
  right_inv y := by
    by_cases hy : y ∈ (ω.activeIncChainRegion l).image ω
    · simp only [hy, ↓reduceDIte, (f.symm ⟨y, hy⟩).2, Subtype.coe_eta, f.apply_symm_apply]
    · have hωy : ω.symm y ∉ ω.activeIncChainRegion l := fun h ↦
        hy (Finset.mem_image.mpr ⟨ω.symm y, h, ω.apply_symm_apply y⟩)
      simp only [hy, ↓reduceDIte, hωy, ω.apply_symm_apply]

@[simp] private lemma replaceActiveInc_apply_mem (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω) {x : Fin n}
    (hx : x ∈ ω.activeIncChainRegion l) : replaceActiveInc l ω f x = (f ⟨x, hx⟩).1 := by
  change (if h : x ∈ ω.activeIncChainRegion l then (f ⟨x, h⟩).1 else ω x) = (f ⟨x, hx⟩).1
  split_ifs; rfl

@[simp] private lemma replaceActiveInc_apply_notMem (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω) {x : Fin n}
    (hx : x ∉ ω.activeIncChainRegion l) : replaceActiveInc l ω f x = ω x := by
  change (if h : x ∈ ω.activeIncChainRegion l then (f ⟨x, h⟩).1 else ω x) = ω x
  split_ifs; rfl

private lemma hasLowerLeftIncChain_replaceActiveInc {l n : ℕ} {ω : Perm (Fin n)}
    {f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω}
    (hf : ∀ x : ω.activeIncChainRegion l, ω.hasLowerLeftIncChain l x.1 (f x).1) :
    (replaceActiveInc l ω f).hasLowerLeftIncChain l = ω.hasLowerLeftIncChain l := by
  have hfwd : ∀ i y, ω.hasLowerLeftIncChain l i y →
      (replaceActiveInc l ω f).hasLowerLeftIncChain l i y := fun i y h ↦ by
    obtain ⟨g, hnot, hgi, hg, hgy⟩ := exists_inactive_lowerLeftIncChain ω h
    refine ⟨g, hgi, fun a b hab ↦ ?_, fun r ↦ ?_⟩
    · simpa only [replaceActiveInc_apply_notMem _ _ _ (hnot _)] using hg hab
    · simpa only [replaceActiveInc_apply_notMem _ _ _ (hnot _)] using hgy r
  ext i y; refine ⟨fun h ↦ ?_, hfwd i y⟩
  obtain ⟨g, hnot', hgi, hg, hgy⟩ := exists_inactive_lowerLeftIncChain (replaceActiveInc l ω f) h
  have hnot : ∀ r, g r ∉ ω.activeIncChainRegion l := fun r hr ↦
    hnot' r ((mem_activeIncChainRegion_iff l _ _).mpr
      (hfwd (g r) _
        (by simpa only [replaceActiveInc_apply_mem _ _ _ hr] using hf ⟨g r, hr⟩)))
  refine ⟨g, hgi, fun a b hab ↦ ?_, fun r ↦ ?_⟩
  · simpa only [replaceActiveInc_apply_notMem _ _ _ (hnot _)] using hg hab
  · simpa only [replaceActiveInc_apply_notMem _ _ _ (hnot _)] using hgy r

private lemma activeIncChainRegion_replaceActiveInc {l n : ℕ} {ω : Perm (Fin n)}
    {f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω}
    (hf : ∀ x : ω.activeIncChainRegion l, ω.hasLowerLeftIncChain l x.1 (f x).1) :
    (replaceActiveInc l ω f).activeIncChainRegion l = ω.activeIncChainRegion l := by
  ext i; rw [mem_activeIncChainRegion_iff, hasLowerLeftIncChain_replaceActiveInc hf]
  by_cases hi : i ∈ ω.activeIncChainRegion l
  · rw [replaceActiveInc_apply_mem _ _ _ hi]
    exact iff_of_true (hf ⟨i, hi⟩) hi
  · rw [replaceActiveInc_apply_notMem _ _ _ hi, ← mem_activeIncChainRegion_iff]

private lemma image_activeIncChainRegion_replaceActiveInc {l n : ℕ} {ω : Perm (Fin n)}
    {f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω}
    (hf : ∀ x : ω.activeIncChainRegion l, ω.hasLowerLeftIncChain l x.1 (f x).1) :
    ((replaceActiveInc l ω f).activeIncChainRegion l).image (replaceActiveInc l ω f) =
      (ω.activeIncChainRegion l).image ω := by
  rw [activeIncChainRegion_replaceActiveInc hf]; ext y; simp only [Finset.mem_image]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hy, replaceActiveInc_apply_mem _ _ _ hx]; exact Finset.mem_image.mp (f ⟨x, hx⟩).2
  · let z := f.symm ⟨y, Finset.mem_image.mpr hy⟩
    exact ⟨z.1, z.2, by rw [replaceActiveInc_apply_mem _ _ _ z.2]; simp [z]⟩

private lemma leftToRightMinima_replaceActiveInc {l n : ℕ} (hl : 1 ≤ l) {ω : Perm (Fin n)}
    {f : ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω}
    (hf : ∀ x : ω.activeIncChainRegion l, ω.hasLowerLeftIncChain l x.1 (f x).1) :
    PaperLib.Equiv.Perm.leftToRightMinima (replaceActiveInc l ω f) =
      PaperLib.Equiv.Perm.leftToRightMinima ω := by
  ext j
  rw [PaperLib.Equiv.Perm.mem_leftToRightMinima, PaperLib.Equiv.Perm.mem_leftToRightMinima]
  by_cases hj : j ∈ ω.activeIncChainRegion l
  · have hnot : ¬ j ∈ PaperLib.Equiv.Perm.leftToRightMinima ω :=
      Finset.disjoint_left.mp (disjoint_activeIncChainRegion_leftToRightMinima hl ω) hj
    rw [PaperLib.Equiv.Perm.mem_leftToRightMinima] at hnot
    refine iff_of_false (fun hmin' ↦ ?_) hnot
    obtain ⟨g, hnot_g, hgj, _, hgy⟩ := exists_inactive_lowerLeftIncChain ω (hf ⟨j, hj⟩)
    have hlt := hmin' (g ⟨0, hl⟩) (hgj ⟨0, hl⟩)
    rw [replaceActiveInc_apply_mem _ _ _ hj,
      replaceActiveInc_apply_notMem _ _ _ (hnot_g _)] at hlt
    exact hlt.asymm (hgy ⟨0, hl⟩)
  · rw [replaceActiveInc_apply_notMem _ _ _ hj]
    refine ⟨fun h i hij ↦ ?_, fun h i hij ↦ ?_⟩
    · by_cases hi : i ∈ ω.activeIncChainRegion l
      · obtain ⟨g, hnot_g, hgi, _, hgy⟩ := exists_inactive_lowerLeftIncChain ω
          ((mem_activeIncChainRegion_iff l ω i).mp hi)
        have h1 := h (g ⟨0, hl⟩) ((hgi ⟨0, hl⟩).trans hij)
        rw [replaceActiveInc_apply_notMem _ _ _ (hnot_g _)] at h1
        exact h1.trans (hgy ⟨0, hl⟩)
      · have h1 := h i hij
        rwa [replaceActiveInc_apply_notMem _ _ _ hi] at h1
    · by_cases hi : i ∈ ω.activeIncChainRegion l
      · rcases hf ⟨i, hi⟩ with ⟨g, hgi, _, hgy⟩
        rw [replaceActiveInc_apply_mem _ _ _ hi]
        exact (h (g ⟨0, hl⟩) ((hgi ⟨0, hl⟩).trans hij)).trans (hgy ⟨0, hl⟩)
      · rw [replaceActiveInc_apply_notMem _ _ _ hi]
        exact h i hij

private def dualBoard (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) (a b : (Fin n)ᵒᵈ) : Prop :=
  ω.hasLowerLeftIncChain l (OrderDual.ofDual a) (OrderDual.ofDual b)

private lemma isFerrersBoard_dualBoard (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) :
    IsFerrersBoard (dualBoard l ω) :=
  (isFerrersBoard_iff _).mpr fun _ _ _ _ ha hb h ↦ hasLowerLeftIncChain_mono ha hb h

private def dualFinset {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n)ᵒᵈ :=
  s.map OrderDual.toDual.toEmbedding

private def elemDualEquiv {n : ℕ} (s : Finset (Fin n)) : s ≃ dualFinset s where
  toFun x := ⟨OrderDual.toDual x.1, Finset.mem_map_of_mem _ x.2⟩
  invFun y := ⟨OrderDual.ofDual y.1, by
    rcases Finset.mem_map.mp y.2 with ⟨x, hx, heq⟩; simpa [← heq] using hx⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def conjDualEquiv {n : ℕ} {s t : Finset (Fin n)} (f : s ≃ t) :
    dualFinset s ≃ dualFinset t :=
  (elemDualEquiv s).symm.trans (f.trans (elemDualEquiv t))

private def unConjDualEquiv {n : ℕ} {s t : Finset (Fin n)} (g : dualFinset s ≃ dualFinset t) :
    s ≃ t :=
  (elemDualEquiv s).trans (g.trans (elemDualEquiv t).symm)

@[simp] private lemma conjDualEquiv_apply {n : ℕ} {s t : Finset (Fin n)} (f : s ≃ t)
    (x : dualFinset s) :
    (conjDualEquiv f x).1 =
      OrderDual.toDual (f ⟨OrderDual.ofDual x.1, ((elemDualEquiv s).symm x).2⟩).1 := rfl

@[simp] private lemma unConjDualEquiv_apply {n : ℕ} {s t : Finset (Fin n)}
    (g : dualFinset s ≃ dualFinset t) (x : s) :
    (unConjDualEquiv g x).1 = OrderDual.ofDual (g (elemDualEquiv s x)).1 := rfl

private lemma isBoardTransversal_conjDual_activeIncEquiv (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) :
    IsBoardTransversal (dualBoard l ω) (conjDualEquiv (activeIncEquiv l ω)) := fun x ↦
  (mem_activeIncChainRegion_iff l ω (OrderDual.ofDual x.1)).mp
    ((elemDualEquiv (ω.activeIncChainRegion l)).symm x).2

private noncomputable def transposedActiveEquiv (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) :
    ω.activeIncChainRegion l ≃ (ω.activeIncChainRegion l).image ω :=
  unConjDualEquiv (FerrersBoard.chainTransposeEquiv (isFerrersBoard_dualBoard l ω)
    ⟨conjDualEquiv (activeIncEquiv l ω), isBoardTransversal_conjDual_activeIncEquiv l ω⟩).1

private lemma hasLowerLeftIncChain_transposedActiveEquiv (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (x : ω.activeIncChainRegion l) :
    ω.hasLowerLeftIncChain l x.1 (transposedActiveEquiv l ω x).1 :=
  (FerrersBoard.chainTransposeEquiv (isFerrersBoard_dualBoard l ω)
    ⟨conjDualEquiv (activeIncEquiv l ω), isBoardTransversal_conjDual_activeIncEquiv l ω⟩).2
    (elemDualEquiv (ω.activeIncChainRegion l) x)

/-- **Backelin–West–Xin prefix-reversal involution** on `Perm (Fin n)`: applies
Krattenthaler's chain-transpose involution to the dualized lower-left `l`-increasing-chain
Ferrers board on `ω.activeIncChainRegion l`, fixing all entries outside
`ω.activeIncChainRegion l`. -/
noncomputable def prefixRevTranspose (l : ℕ) {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  replaceActiveInc l ω (transposedActiveEquiv l ω)

private lemma chainTransposeEquiv_congr {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F₁ F₂ : α → β → Prop} (hF : F₁ = F₂) (hF₁ : IsFerrersBoard F₁) (hF₂ : IsFerrersBoard F₂)
    {s₁ s₂ : Finset α} (hs : s₁ = s₂) {t₁ t₂ : Finset β} (ht : t₁ = t₂)
    (g₁ : {g : s₁ ≃ t₁ // IsBoardTransversal F₁ g})
    (g₂ : {g : s₂ ≃ t₂ // IsBoardTransversal F₂ g})
    (hg : ∀ x : s₁, (g₁.1 x).1 = (g₂.1 ⟨x.1, hs ▸ x.2⟩).1) (x : s₁) :
    ((FerrersBoard.chainTransposeEquiv hF₁ g₁).1 x).1 =
      ((FerrersBoard.chainTransposeEquiv hF₂ g₂).1 ⟨x.1, hs ▸ x.2⟩).1 := by
  subst hF; subst hs; subst ht
  have hg_eq : g₁ = g₂ := Subtype.ext <| Equiv.ext fun y ↦ Subtype.ext (hg y)
  have hF_eq : hF₁ = hF₂ := Subsingleton.elim _ _
  rw [hg_eq, hF_eq]

private lemma conjDual_activeIncEquiv_prefixRevTranspose (l : ℕ) {n : ℕ} (ω : Perm (Fin n))
    (z : dualFinset ((ω.prefixRevTranspose l).activeIncChainRegion l)) :
    (conjDualEquiv (activeIncEquiv l (ω.prefixRevTranspose l)) z).1 =
      ((FerrersBoard.chainTransposeEquiv (isFerrersBoard_dualBoard l ω)
        ⟨conjDualEquiv (activeIncEquiv l ω),
          isBoardTransversal_conjDual_activeIncEquiv l ω⟩).1
        ⟨z.1, (congrArg dualFinset
          (activeIncChainRegion_replaceActiveInc
            (hasLowerLeftIncChain_transposedActiveEquiv l ω))) ▸ z.2⟩).1 := by
  have hf := hasLowerLeftIncChain_transposedActiveEquiv l ω
  have hz : OrderDual.ofDual z.1 ∈ ω.activeIncChainRegion l :=
    activeIncChainRegion_replaceActiveInc hf ▸ ((elemDualEquiv _).symm z).2
  change OrderDual.toDual (replaceActiveInc l ω (transposedActiveEquiv l ω)
    (OrderDual.ofDual z.1)) = _
  rw [replaceActiveInc_apply_mem l ω (transposedActiveEquiv l ω) hz]
  rfl

/-- `Equiv.Perm.prefixRevTranspose l` is an involution on `Perm (Fin n)`. -/
theorem prefixRevTranspose_involutive (l : ℕ) {n : ℕ} :
    Function.Involutive (prefixRevTranspose l (n := n)) := fun ω ↦ by
  set ω' := ω.prefixRevTranspose l
  have hf := hasLowerLeftIncChain_transposedActiveEquiv l ω
  have hF : dualBoard l ω' = dualBoard l ω := by
    funext a b; exact congrFun (congrFun (hasLowerLeftIncChain_replaceActiveInc hf) _) _
  have hs : ω'.activeIncChainRegion l = ω.activeIncChainRegion l :=
    activeIncChainRegion_replaceActiveInc hf
  have ht : (ω'.activeIncChainRegion l).image ω' = (ω.activeIncChainRegion l).image ω :=
    image_activeIncChainRegion_replaceActiveInc hf
  apply Equiv.ext; intro x
  by_cases hx : x ∈ ω.activeIncChainRegion l
  · have hx' : x ∈ ω'.activeIncChainRegion l := hs.symm ▸ hx
    change replaceActiveInc l ω' (transposedActiveEquiv l ω') x = ω x
    rw [replaceActiveInc_apply_mem _ _ _ hx', transposedActiveEquiv, unConjDualEquiv_apply]
    let g₀ : {g : dualFinset (ω.activeIncChainRegion l) ≃
        dualFinset ((ω.activeIncChainRegion l).image ω) //
        IsBoardTransversal (dualBoard l ω) g} :=
      ⟨conjDualEquiv (activeIncEquiv l ω), isBoardTransversal_conjDual_activeIncEquiv l ω⟩
    let g₁ : {g : dualFinset (ω'.activeIncChainRegion l) ≃
        dualFinset ((ω'.activeIncChainRegion l).image ω') //
        IsBoardTransversal (dualBoard l ω') g} :=
      ⟨conjDualEquiv (activeIncEquiv l ω'), isBoardTransversal_conjDual_activeIncEquiv l ω'⟩
    have hcongr := chainTransposeEquiv_congr hF (isFerrersBoard_dualBoard l ω')
      (isFerrersBoard_dualBoard l ω) (congrArg dualFinset hs) (congrArg dualFinset ht) g₁
      (FerrersBoard.chainTransposeEquiv (isFerrersBoard_dualBoard l ω) g₀)
      (conjDual_activeIncEquiv_prefixRevTranspose l ω)
      (elemDualEquiv (ω'.activeIncChainRegion l) ⟨x, hx'⟩)
    change OrderDual.ofDual ((FerrersBoard.chainTransposeEquiv _ g₁).1 _).1 = ω x
    rw [hcongr, FerrersBoard.chainTransposeEquiv_involutive (isFerrersBoard_dualBoard l ω) g₀]
    rfl
  · have hx' : x ∉ ω'.activeIncChainRegion l := fun h ↦ hx (hs ▸ h)
    change replaceActiveInc l ω' (transposedActiveEquiv l ω') x = ω x
    rw [replaceActiveInc_apply_notMem _ _ _ hx']
    exact replaceActiveInc_apply_notMem _ _ _ hx

/-- `prefixRevTranspose l` preserves the set of left-to-right minima when `1 ≤ l`. -/
theorem leftToRightMinima_prefixRevTranspose {l n : ℕ} (hl : 1 ≤ l) (ω : Perm (Fin n)) :
    PaperLib.Equiv.Perm.leftToRightMinima (ω.prefixRevTranspose l) =
      PaperLib.Equiv.Perm.leftToRightMinima ω :=
  leftToRightMinima_replaceActiveInc hl (hasLowerLeftIncChain_transposedActiveEquiv l ω)

/-- `prefixRevTranspose l` fixes `ω` pointwise on `PaperLib.Equiv.Perm.leftToRightMinima ω`
when `1 ≤ l`. -/
theorem prefixRevTranspose_apply_of_mem_leftToRightMinima {l n : ℕ} (hl : 1 ≤ l)
    (ω : Perm (Fin n)) {j : Fin n} (hj : j ∈ PaperLib.Equiv.Perm.leftToRightMinima ω) :
    ω.prefixRevTranspose l j = ω j :=
  replaceActiveInc_apply_notMem _ _ _
    (Finset.disjoint_right.mp (disjoint_activeIncChainRegion_leftToRightMinima hl ω) hj)

private lemma isOrderIsomorphic_iff_of_lt {ι α β : Type*} [LinearOrder ι] [LinearOrder α]
    [LinearOrder β] {u : ι → α} {v : ι → β} (hu : Function.Injective u)
    (hv : Function.Injective v) :
    IsOrderIsomorphic u v ↔ ∀ a b, a < b → (u a < u b ↔ v a < v b) := by
  refine ⟨fun h a b _ ↦ h a b, fun h a b ↦ ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact h a b hab
  · simp
  · refine ⟨fun hub ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ hub.asymm ((h b a hba).mpr hlt))
      (hv.ne hba.ne'), fun hvb ↦ lt_of_le_of_ne
      (not_lt.mp fun hlt ↦ hvb.asymm ((h b a hba).mp hlt)) (hu.ne hba.ne')⟩

private lemma containsPattern_increasingPerm_iff {k n : ℕ} (hk : 0 < k) (ω : Perm (Fin n)) :
    ω.ContainsPattern (PatternPerm.increasingPerm k hk) ↔
      ∃ e : Fin k ↪o Fin n, StrictMono (fun i ↦ ω (e i)) := by
  rw [containsPattern_iff_exists_orderEmbedding]
  exact exists_congr fun e ↦ ⟨fun h a b hab ↦ (h a b).mpr hab, fun h i j ↦ h.lt_iff_lt⟩

private lemma activeIncChainRegion_eq_empty_of_avoids_le_succ {k l n : ℕ} (hk : 0 < k)
    (hkl : k ≤ l + 1) {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern (PatternPerm.increasingPerm k hk)) :
    ω.activeIncChainRegion l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_activeIncChainRegion_iff l ω x).mp hx with ⟨g, hgx, hg, hgy⟩
  let e : Fin (l + 1) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun i ↦ if hi : i.val < l then g ⟨i.val, hi⟩ else x)
    (fun a b hab ↦ by
      dsimp only
      split_ifs with ha hb hb
      · exact g.strictMono (Fin.mk_lt_mk.mpr hab)
      · exact hgx ⟨a.val, ha⟩
      · omega
      · exfalso; have := a.isLt; have := b.isLt; omega)
  have hsm : StrictMono (fun i ↦ ω (e i)) := fun a b hab ↦ by
    change ω (if hi : a.val < l then g ⟨a.val, hi⟩ else x) <
      ω (if hi : b.val < l then g ⟨b.val, hi⟩ else x)
    split_ifs with ha hb hb
    · exact hg (Fin.mk_lt_mk.mpr hab)
    · exact hgy ⟨a.val, ha⟩
    · omega
    · exfalso; have := a.isLt; have := b.isLt; omega
  have hc1 : ω.ContainsPattern (PatternPerm.increasingPerm (l + 1) (Nat.succ_pos l)) :=
    (containsPattern_increasingPerm_iff (Nat.succ_pos l) ω).mpr ⟨e, hsm⟩
  exact hω (hc1.of_le (PatternPerm.increasingPerm_le_increasingPerm hk (Nat.succ_pos l) hkl))

private lemma avoidsPattern_increasingPerm_iff_avoidsIncreasingChain {k l n : ℕ}
    (hk : 0 < k) (hlk : l + 2 ≤ k) (ω : Perm (Fin n)) :
    ω.AvoidsPattern (PatternPerm.increasingPerm k hk) ↔
      FerrersBoard.AvoidsIncreasingChain (k - l) (conjDualEquiv (activeIncEquiv l ω)) := by
  set d := k - l
  have hd : 0 < d := by omega
  rw [avoidsPattern_def, containsPattern_increasingPerm_iff,
    FerrersBoard.avoidsIncreasingChain_def]
  apply not_congr
  constructor
  · rintro ⟨e, he⟩
    let g : Fin l ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun r ↦ e ⟨r.val, by omega⟩) (fun a b hab ↦ e.strictMono (Fin.mk_lt_mk.mpr hab))
    have hact : ∀ q : Fin d, e ⟨l + q.val, by omega⟩ ∈ ω.activeIncChainRegion l := fun q ↦
      (mem_activeIncChainRegion_iff l ω _).mpr ⟨g,
        fun r ↦ e.strictMono (Fin.mk_lt_mk.mpr (by omega)),
        fun a b hab ↦ he (Fin.mk_lt_mk.mpr hab),
        fun r ↦ he (Fin.mk_lt_mk.mpr (by omega))⟩
    let gd : Fin d ↪o dualFinset (ω.activeIncChainRegion l) := OrderEmbedding.ofStrictMono
      (fun q ↦ elemDualEquiv _ ⟨e ⟨l + q.rev.val, by omega⟩, hact q.rev⟩)
      (fun a b hab ↦ by
        change e ⟨l + b.rev.val, _⟩ < e ⟨l + a.rev.val, _⟩
        exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.rev_lt_rev.mpr hab) l)))
    refine ⟨gd, fun a b hab ↦ ?_⟩
    change ω (e ⟨l + b.rev.val, _⟩) < ω (e ⟨l + a.rev.val, _⟩)
    exact he (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.rev_lt_rev.mpr hab) l))
  · rintro ⟨gd, hgd⟩
    let h : Fin d ↪o ω.activeIncChainRegion l := OrderEmbedding.ofStrictMono
      (fun q ↦ (elemDualEquiv _).symm (gd q.rev))
      (fun a b hab ↦ by
        change OrderDual.ofDual (gd a.rev).1 < OrderDual.ofDual (gd b.rev).1
        exact gd.strictMono (Fin.rev_lt_rev.mpr hab))
    rcases (mem_activeIncChainRegion_iff l ω (h ⟨0, hd⟩).1).mp (h ⟨0, hd⟩).2 with
      ⟨g, hgi, hgm, hgy⟩
    let e : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun i ↦ if hi : i.val < l then g ⟨i.val, hi⟩ else (h ⟨i.val - l, by omega⟩).1)
      (fun a b hab ↦ by
        dsimp only; split_ifs with ha hb hb
        · exact g.strictMono (Fin.mk_lt_mk.mpr hab)
        · exact (hgi ⟨a.val, ha⟩).trans_le
            (Subtype.coe_le_coe.mpr (h.monotone (Fin.mk_le_mk.mpr (by omega))))
        · omega
        · exact Subtype.coe_lt_coe.mpr (h.strictMono (Fin.mk_lt_mk.mpr (by omega))))
    refine ⟨e, fun a b hab ↦ ?_⟩
    have hsm_h : StrictMono (fun q : Fin d ↦ ω (h q).1) := fun x y hxy ↦ by
      have hlt : (conjDualEquiv (activeIncEquiv l ω) (gd y.rev)).1 <
          (conjDualEquiv (activeIncEquiv l ω) (gd x.rev)).1 := hgd (Fin.rev_lt_rev.mpr hxy)
      exact OrderDual.toDual_lt_toDual.mp hlt
    change ω (if hi : a.val < l then g ⟨a.val, hi⟩ else (h ⟨a.val - l, _⟩).1) <
      ω (if hi : b.val < l then g ⟨b.val, hi⟩ else (h ⟨b.val - l, _⟩).1)
    split_ifs with ha hb hb
    · exact hgm (Fin.mk_lt_mk.mpr hab)
    · exact (hgy ⟨a.val, ha⟩).trans_le (hsm_h.monotone (Fin.mk_le_mk.mpr (by omega)))
    · omega
    · exact hsm_h (Fin.mk_lt_mk.mpr (by omega))

private lemma avoidsPattern_prefixRevPerm_iff_avoidsDecreasingInBoard {k l n : ℕ}
    (hk : 0 < k) (hlk : l + 2 ≤ k) (ω : Perm (Fin n)) :
    ω.AvoidsPattern (PatternPerm.prefixRevPerm k l hk) ↔
      FerrersBoard.AvoidsDecreasingInBoard (dualBoard l ω) (k - l)
        (conjDualEquiv (activeIncEquiv l ω)) := by
  set d := k - l
  have hd : 0 < d := by omega
  let q0 : Fin d := ⟨0, hd⟩
  let qmax : Fin d := ⟨d - 1, by omega⟩
  rw [avoidsPattern_def, containsPattern_iff_exists_orderEmbedding,
    FerrersBoard.avoidsDecreasingInBoard_def]
  apply not_congr
  constructor
  · rintro ⟨e, he⟩
    have hiso := (isOrderIsomorphic_iff_of_lt (ω.injective.comp e.injective)
      (PatternPerm.prefixRevPerm k l hk).perm.injective).mp he
    have hlt_perm : ∀ a b : Fin (PatternPerm.prefixRevPerm k l hk).size, a < b →
        (ω (e a) < ω (e b) ↔ b.val < l ∨ a.val < l) := fun a b hab ↦
      (hiso a b hab).trans <| by
        rw [Fin.lt_def, PatternPerm.val_perm_prefixRevPerm, PatternPerm.val_perm_prefixRevPerm]
        have ha_lt : a.val < k := by simpa using a.isLt
        have hb_lt : b.val < k := by simpa using b.isLt
        have hab_v : a.val < b.val := hab
        split_ifs <;> omega
    let g : Fin l ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun r ↦ e ⟨r.val, by simp; omega⟩) (fun a b hab ↦ e.strictMono (Fin.mk_lt_mk.mpr hab))
    have hanti : StrictAnti (fun q : Fin d ↦ ω (e ⟨l + q.val, by simp; omega⟩)) :=
      fun a b hab ↦ by
        have hnot :
            ¬ ω (e ⟨l + a.val, by simp; omega⟩) < ω (e ⟨l + b.val, by simp; omega⟩) := by
          rw [hlt_perm _ _ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab l))]; dsimp; omega
        refine lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ ?_
        have hinj : l + b.val = l + a.val :=
          Fin.mk.inj_iff.mp (e.injective (ω.injective heq))
        exact (Nat.add_lt_add_left (Fin.lt_def.mp hab) l).ne' hinj
    have hbase : ω.hasLowerLeftIncChain l (e ⟨l + q0.val, by simp; omega⟩)
        (ω (e ⟨l + qmax.val, by simp; omega⟩)) :=
      ⟨g, fun r ↦ e.strictMono (Fin.mk_lt_mk.mpr (by dsimp [q0]; omega)),
       fun a b hab ↦ (hlt_perm _ _ (Fin.mk_lt_mk.mpr hab)).mpr (Or.inl b.isLt),
       fun r ↦ (hlt_perm _ _ (Fin.mk_lt_mk.mpr (by dsimp [qmax]; omega))).mpr (Or.inr r.isLt)⟩
    have hact : ∀ q : Fin d, e ⟨l + q.val, by simp; omega⟩ ∈ ω.activeIncChainRegion l :=
      fun q ↦
        (mem_activeIncChainRegion_iff l ω _).mpr <| hasLowerLeftIncChain_mono
          (e.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right l q.val)))
          (hanti.antitone (show q ≤ qmax from Fin.mk_le_mk.mpr (by omega))) hbase
    let gd : Fin d ↪o dualFinset (ω.activeIncChainRegion l) := OrderEmbedding.ofStrictMono
      (fun q ↦ elemDualEquiv _ ⟨e ⟨l + q.rev.val, by simp; omega⟩, hact q.rev⟩)
      (fun a b hab ↦ by
        change e ⟨l + b.rev.val, _⟩ < e ⟨l + a.rev.val, _⟩
        exact e.strictMono
          (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.rev_lt_rev.mpr hab) l)))
    refine ⟨gd, fun a b hab ↦ ?_, fun _ ↦ ?_⟩
    · change ω (e ⟨l + a.rev.val, _⟩) < ω (e ⟨l + b.rev.val, _⟩)
      exact hanti (Fin.rev_lt_rev.mpr hab)
    · change ω.hasLowerLeftIncChain l (e ⟨l + (⟨d - 1, _⟩ : Fin d).rev.val, _⟩)
        (ω (e ⟨l + (⟨0, hd⟩ : Fin d).rev.val, _⟩))
      have hr0 : (⟨d - 1, by omega⟩ : Fin d).rev.val = q0.val := by simp [Fin.rev, q0]; omega
      have hrd : (⟨0, hd⟩ : Fin d).rev.val = qmax.val := by simp [Fin.rev, qmax]
      simpa only [hr0, hrd] using hbase
  · rintro ⟨gd, hgd, hFb⟩
    let h : Fin d ↪o ω.activeIncChainRegion l := OrderEmbedding.ofStrictMono
      (fun q ↦ (elemDualEquiv _).symm (gd q.rev))
      (fun a b hab ↦ by
        change OrderDual.ofDual (gd a.rev).1 < OrderDual.ofDual (gd b.rev).1
        exact gd.strictMono (Fin.rev_lt_rev.mpr hab))
    have hanti_h : StrictAnti (fun q : Fin d ↦ ω (h q).1) := fun x y hxy ↦ by
      have hlt : (conjDualEquiv (activeIncEquiv l ω) (gd x.rev)).1 <
          (conjDualEquiv (activeIncEquiv l ω) (gd y.rev)).1 := hgd (Fin.rev_lt_rev.mpr hxy)
      exact OrderDual.toDual_lt_toDual.mp hlt
    have hbase : ω.hasLowerLeftIncChain l (h ⟨0, hd⟩).1 (ω (h ⟨d - 1, by omega⟩).1) := by
      have hb : ω.hasLowerLeftIncChain l (OrderDual.ofDual (gd ⟨d - 1, by omega⟩).1)
          (ω (OrderDual.ofDual (gd ⟨0, hd⟩).1)) := hFb hd
      have hr0 : (⟨0, hd⟩ : Fin d).rev = ⟨d - 1, by omega⟩ := by ext; simp [Fin.rev]
      have hrd : (⟨d - 1, by omega⟩ : Fin d).rev = ⟨0, hd⟩ := by ext; simp [Fin.rev]; omega
      change ω.hasLowerLeftIncChain l (OrderDual.ofDual (gd (⟨0, hd⟩ : Fin d).rev).1)
        (ω (OrderDual.ofDual (gd (⟨d - 1, by omega⟩ : Fin d).rev).1))
      rwa [hr0, hrd]
    rcases hbase with ⟨g, hgi, hgm, hgy⟩
    let e : Fin (PatternPerm.prefixRevPerm k l hk).size ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun i ↦ if hi : i.val < l then g ⟨i.val, hi⟩
        else (h ⟨i.val - l, by have := i.isLt; simp at this; omega⟩).1)
      (fun a b hab ↦ by
        have hb_lt : b.val < k := by simpa using b.isLt
        dsimp only; split_ifs with ha hb hb
        · exact g.strictMono (Fin.mk_lt_mk.mpr hab)
        · exact (hgi ⟨a.val, ha⟩).trans_le
            (Subtype.coe_le_coe.mpr (h.monotone (Fin.mk_le_mk.mpr (by omega))))
        · omega
        · exact Subtype.coe_lt_coe.mpr (h.strictMono (Fin.mk_lt_mk.mpr (by omega))))
    refine ⟨e, (isOrderIsomorphic_iff_of_lt (ω.injective.comp e.injective)
      (PatternPerm.prefixRevPerm k l hk).perm.injective).mpr fun a b hab ↦ ?_⟩
    have ha_lt : a.val < k := by simpa using a.isLt
    have hb_lt : b.val < k := by simpa using b.isLt
    have hab_v : a.val < b.val := hab
    change (ω (if hi : a.val < l then g ⟨a.val, hi⟩ else (h ⟨a.val - l, _⟩).1) <
      ω (if hi : b.val < l then g ⟨b.val, hi⟩ else (h ⟨b.val - l, _⟩).1)) ↔ _
    rw [show ((PatternPerm.prefixRevPerm k l hk).perm a <
          (PatternPerm.prefixRevPerm k l hk).perm b) ↔
        ((PatternPerm.prefixRevPerm k l hk).perm a).val <
          ((PatternPerm.prefixRevPerm k l hk).perm b).val from Fin.lt_def,
      PatternPerm.val_perm_prefixRevPerm, PatternPerm.val_perm_prefixRevPerm]
    split_ifs with ha hb hb
    · exact iff_of_true (hgm (Fin.mk_lt_mk.mpr hab)) hab_v
    · exact iff_of_true ((hgy ⟨a.val, ha⟩).trans_le
        (hanti_h.antitone (Fin.mk_le_mk.mpr (by omega)))) (by omega)
    · omega
    · exact iff_of_false (hanti_h (Fin.mk_lt_mk.mpr (by omega))).asymm (by omega)

private lemma avoidsDecreasingInBoard_congr {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F₁ F₂ : α → β → Prop} (hF : F₁ = F₂) (d : ℕ) {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    {t₁ t₂ : Finset β} (ht : t₁ = t₂) (f₁ : s₁ ≃ t₁) (f₂ : s₂ ≃ t₂)
    (hf : ∀ x : s₁, (f₁ x).1 = (f₂ ⟨x.1, hs ▸ x.2⟩).1) :
    FerrersBoard.AvoidsDecreasingInBoard F₁ d f₁ ↔
      FerrersBoard.AvoidsDecreasingInBoard F₂ d f₂ := by
  subst hF; subst hs; subst ht
  have hf_eq : f₁ = f₂ := Equiv.ext fun y ↦ Subtype.ext (hf y)
  rw [hf_eq]

/-- `prefixRevTranspose l` exchanges avoidance of `increasingPerm k hk` and
`prefixRevPerm k l hk` for all `k > 0` and `l : ℕ`. -/
theorem avoidsPattern_prefixRevPerm_prefixRevTranspose_iff {k l n : ℕ} (hk : 0 < k)
    (ω : Perm (Fin n)) :
    (ω.prefixRevTranspose l).AvoidsPattern (PatternPerm.prefixRevPerm k l hk) ↔
      ω.AvoidsPattern (PatternPerm.increasingPerm k hk) := by
  by_cases hkl : k ≤ l + 1
  · rw [PatternPerm.prefixRevPerm_eq_increasingPerm_of_le hk hkl]
    have hfix : ∀ τ : Perm (Fin n), τ.AvoidsPattern (PatternPerm.increasingPerm k hk) →
        τ.prefixRevTranspose l = τ := fun τ hτ ↦ by
      have hemp := activeIncChainRegion_eq_empty_of_avoids_le_succ hk hkl hτ
      apply Equiv.ext; intro x
      exact replaceActiveInc_apply_notMem l τ (transposedActiveEquiv l τ)
        (by rw [hemp]; exact Finset.notMem_empty x)
    refine ⟨fun h' ↦ ?_, fun h ↦ by rwa [hfix ω h]⟩
    have h'' := hfix (ω.prefixRevTranspose l) h'
    rw [prefixRevTranspose_involutive l ω] at h''
    rwa [h'']
  · have hlk2 : l + 2 ≤ k := by omega
    set ω' := ω.prefixRevTranspose l
    rw [avoidsPattern_prefixRevPerm_iff_avoidsDecreasingInBoard hk hlk2 ω',
      avoidsPattern_increasingPerm_iff_avoidsIncreasingChain hk hlk2 ω]
    have hf := hasLowerLeftIncChain_transposedActiveEquiv l ω
    have hF : dualBoard l ω' = dualBoard l ω := by
      funext a b; exact congrFun (congrFun (hasLowerLeftIncChain_replaceActiveInc hf) _) _
    have hs : dualFinset (ω'.activeIncChainRegion l) = dualFinset (ω.activeIncChainRegion l) :=
      congrArg dualFinset (activeIncChainRegion_replaceActiveInc hf)
    have ht : dualFinset ((ω'.activeIncChainRegion l).image ω') =
        dualFinset ((ω.activeIncChainRegion l).image ω) :=
      congrArg dualFinset (image_activeIncChainRegion_replaceActiveInc hf)
    let g₀ : {g : dualFinset (ω.activeIncChainRegion l) ≃
        dualFinset ((ω.activeIncChainRegion l).image ω) //
        IsBoardTransversal (dualBoard l ω) g} :=
      ⟨conjDualEquiv (activeIncEquiv l ω), isBoardTransversal_conjDual_activeIncEquiv l ω⟩
    rw [← FerrersBoard.avoidsDecreasingInBoard_chainTransposeEquiv_iff
      (isFerrersBoard_dualBoard l ω) (k - l) g₀]
    exact avoidsDecreasingInBoard_congr hF (k - l) hs ht (conjDualEquiv (activeIncEquiv l ω'))
      (FerrersBoard.chainTransposeEquiv (isFerrersBoard_dualBoard l ω) g₀).1
      (conjDual_activeIncEquiv_prefixRevTranspose l ω)

/-- `prefixRevTranspose l` also converts avoidance of `prefixRevPerm k l hk` back into
avoidance of `increasingPerm k hk`. -/
theorem avoidsPattern_increasingPerm_prefixRevTranspose_iff {k l n : ℕ} (hk : 0 < k)
    (ω : Perm (Fin n)) :
    (ω.prefixRevTranspose l).AvoidsPattern (PatternPerm.increasingPerm k hk) ↔
      ω.AvoidsPattern (PatternPerm.prefixRevPerm k l hk) := by
  have h :=
    avoidsPattern_prefixRevPerm_prefixRevTranspose_iff hk (l := l) (ω.prefixRevTranspose l)
  rw [prefixRevTranspose_involutive l ω] at h
  exact h.symm

/-- **Backelin–West–Xin prefix-reversal bijection**: explicit bijection between permutations
of `Fin n` avoiding `1 2 ... k` and permutations of `Fin n` avoiding
`1 2 ... l k (k - 1) ... (l + 1)` for every `k > 0` and `l : ℕ`. -/
noncomputable def avoidsIncreasingEquivPrefixRev {k l : ℕ} (hk : 0 < k) (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern (PatternPerm.increasingPerm k hk)} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern (PatternPerm.prefixRevPerm k l hk)} where
  toFun ω := ⟨ω.1.prefixRevTranspose l,
    (avoidsPattern_prefixRevPerm_prefixRevTranspose_iff hk ω.1).mpr ω.2⟩
  invFun ω := ⟨ω.1.prefixRevTranspose l,
    (avoidsPattern_increasingPerm_prefixRevTranspose_iff hk ω.1).mpr ω.2⟩
  left_inv ω := Subtype.ext (prefixRevTranspose_involutive l ω.1)
  right_inv ω := Subtype.ext (prefixRevTranspose_involutive l ω.1)

@[simp, grind =] theorem coe_avoidsIncreasingEquivPrefixRev {k l : ℕ} (hk : 0 < k) {n : ℕ}
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern (PatternPerm.increasingPerm k hk)}) :
    (avoidsIncreasingEquivPrefixRev (l := l) hk n ω).1 = ω.1.prefixRevTranspose l := by rfl

@[simp, grind =] theorem coe_avoidsIncreasingEquivPrefixRev_symm {k l : ℕ} (hk : 0 < k) {n : ℕ}
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern (PatternPerm.prefixRevPerm k l hk)}) :
    ((avoidsIncreasingEquivPrefixRev (l := l) hk n).symm ω).1 =
      ω.1.prefixRevTranspose l := by rfl

/-- When `1 ≤ l`, `avoidsIncreasingEquivPrefixRev` preserves the set of left-to-right minima. -/
theorem leftToRightMinima_avoidsIncreasingEquivPrefixRev {k l n : ℕ} (hk : 0 < k) (hl : 1 ≤ l)
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern (PatternPerm.increasingPerm k hk)}) :
    PaperLib.Equiv.Perm.leftToRightMinima (avoidsIncreasingEquivPrefixRev (l := l) hk n ω).1 =
      PaperLib.Equiv.Perm.leftToRightMinima ω.1 :=
  leftToRightMinima_prefixRevTranspose hl ω.1

/-- When `1 ≤ l`, `avoidsIncreasingEquivPrefixRev` fixes every left-to-right minimum value. -/
theorem avoidsIncreasingEquivPrefixRev_apply_of_mem_leftToRightMinima {k l n : ℕ} (hk : 0 < k)
    (hl : 1 ≤ l)
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern (PatternPerm.increasingPerm k hk)})
    {j : Fin n} (hj : j ∈ PaperLib.Equiv.Perm.leftToRightMinima ω.1) :
    (avoidsIncreasingEquivPrefixRev (l := l) hk n ω).1 j = ω.1 j :=
  prefixRevTranspose_apply_of_mem_leftToRightMinima hl ω.1 hj

/-- Equinumerosity of `increasingPerm k hk`-avoiding and `prefixRevPerm k l hk`-avoiding
permutations of `Fin n`. -/
theorem card_avoidsPattern_increasingPerm_eq_prefixRevPerm {k l : ℕ} (hk : 0 < k) (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
      ω.AvoidsPattern (PatternPerm.increasingPerm k hk)).card =
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
      ω.AvoidsPattern (PatternPerm.prefixRevPerm k l hk)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (avoidsIncreasingEquivPrefixRev (l := l) hk n)

end BackelinWestXin

end Equiv.Perm

namespace PatternPerm

/-- **Backelin–West–Xin theorem**: `increasingPerm k hk` (`1 2 ... k`) is Wilf-equivalent to
`prefixRevPerm k l hk` (`1 2 ... l k (k - 1) ... (l + 1)`) for every `k > 0` and `l : ℕ`. -/
theorem isWilfEquivalent_increasingPerm_prefixRevPerm {k l : ℕ} (hk : 0 < k) :
    IsWilfEquivalent (increasingPerm k hk) (prefixRevPerm k l hk) :=
  isWilfEquivalent_of_equiv fun n ↦ Equiv.Perm.avoidsIncreasingEquivPrefixRev (l := l) hk n

end PatternPerm
