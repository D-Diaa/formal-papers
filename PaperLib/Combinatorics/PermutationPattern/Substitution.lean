module

public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture

/-!
# Block Substitution, Simple Permutations, and Substitution Closures

Block substitution `PatternPerm.subst`, block-interval closure `PatternPerm.IsBlockInterval` and
simple permutations `PatternPerm.IsSimplePerm` (with their Pigeonhole partition characterization),
substitution-closed classes `PatternPerm.IsPermSubstClosed` and the downward-closed substitution
closure `PatternPerm.permSubstClosure` of a generating set, and the parity-interleaving pattern
`PatternPerm.interleavingPattern` showing that every bounded-size substitution closure omits a
simple pattern of length `2 * d`.

## Main declarations

- `PatternPerm.subst`, `PatternPerm.permSubstEquiv`, `PatternPerm.permSubstBlock`,
  `PatternPerm.size_subst`, `PatternPerm.subperm_block_eq`, `PatternPerm.le_subst`,
  `PatternPerm.le_subst_of_le`, `PatternPerm.subst_perm1_left`, `PatternPerm.subst_unif`,
  `PatternPerm.subst_subst`: block substitution and its subpermutation and order properties.
- `PatternPerm.IsBlockInterval`, `PatternPerm.IsSimplePerm`,
  `PatternPerm.IsSimplePerm.eq_univ_of_partition`: interval closure, simple permutations, and the
  partition characterization via the Pigeonhole Principle.
- `PatternPerm.IsPermSubstClosed`, `PatternPerm.permSubstClosure`,
  `PatternPerm.isPermSubstClosed_permSubstClosure`, `PatternPerm.downward_closed_permSubstClosure`,
  `PatternPerm.mem_permSubstClosure_of_le_mem`: substitution-closed classes and generated closures.
- `PatternPerm.interleavingPattern`, `PatternPerm.size_interleavingPattern`,
  `PatternPerm.interleavingPattern_two`, `PatternPerm.isSimplePerm_interleavingPattern`,
  `PatternPerm.not_mem_permSubstClosure_interleavingPattern`: parity-interleaving pattern, its
  simplicity, and exclusion from bounded-size substitution closures.
-/

@[expose] public section

namespace PatternPerm

section BlockSubstitution

private lemma sum_prefix_eq_sum_Iio {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    (∑ k : Fin i, n (Fin.castLE i.isLt.le k)) = ∑ k ∈ Finset.Iio i, n k := by
  refine Finset.sum_bij (fun k _ ↦ Fin.castLE i.isLt.le k) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_Iio.mpr (Fin.lt_def.mpr k.isLt)
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    have hlt : k.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
    exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma val_finSigmaFinEquiv {m : ℕ} {n : Fin m → ℕ} (i : Fin m) (r : Fin (n i)) :
    (finSigmaFinEquiv ⟨i, r⟩).val = ∑ k ∈ Finset.Iio i, n k + r.val := by
  rw [finSigmaFinEquiv_apply, ← sum_prefix_eq_sum_Iio]

private lemma finSigmaFinEquiv_lt_of_lt {m : ℕ} {n : Fin m → ℕ} {i j : Fin m}
    (hij : i < j) (r : Fin (n i)) (s : Fin (n j)) :
    finSigmaFinEquiv ⟨i, r⟩ < finSigmaFinEquiv ⟨j, s⟩ := by
  rw [Fin.lt_def, val_finSigmaFinEquiv, val_finSigmaFinEquiv]
  have hi_mem : i ∈ Finset.Iio j := Finset.mem_Iio.mpr hij
  have hsub : Finset.Iio i ⊆ (Finset.Iio j).erase i := fun x hx ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hx).ne,
      Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hx).trans hij)⟩
  have hsum : (∑ k ∈ Finset.Iio i, n k) + n i ≤ ∑ k ∈ Finset.Iio j, n k := by
    calc
      (∑ k ∈ Finset.Iio i, n k) + n i
          ≤ (∑ k ∈ (Finset.Iio j).erase i, n k) + n i :=
        Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) _
      _ = ∑ k ∈ Finset.Iio j, n k := by
        rw [add_comm, Finset.add_sum_erase _ _ hi_mem]
  have hr : r.val < n i := r.isLt
  omega

/-- Strict order on `(i : Fin m) × Fin (n i)` transferred along `finSigmaFinEquiv` is
lexicographic order. -/
theorem finSigmaFinEquiv_lt_iff {m : ℕ} {n : Fin m → ℕ}
    (a b : (i : Fin m) × Fin (n i)) :
    finSigmaFinEquiv a < finSigmaFinEquiv b ↔
      a.1 < b.1 ∨ (∃ _ : a.1 = b.1, a.2.val < b.2.val) := by
  rcases a with ⟨i, r⟩
  rcases b with ⟨j, s⟩
  constructor
  · intro hlt
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl hij
    · refine Or.inr ⟨rfl, ?_⟩
      rw [Fin.lt_def, val_finSigmaFinEquiv, val_finSigmaFinEquiv] at hlt
      dsimp only
      omega
    · exact absurd (finSigmaFinEquiv_lt_of_lt hij s r) (not_lt_of_gt hlt)
  · rintro (hij | ⟨rfl, hrs⟩)
    · exact finSigmaFinEquiv_lt_of_lt hij r s
    · rw [Fin.lt_def, val_finSigmaFinEquiv, val_finSigmaFinEquiv]
      dsimp only at hrs ⊢
      omega

private lemma sigma_mk_cast_eq {α : Type*} (n : α → ℕ) {i j : α} (h : i = j)
    (x : Fin (n j)) : (⟨i, x.cast (by rw [h])⟩ : (a : α) × Fin (n a)) = ⟨j, x⟩ := by
  subst h; rfl

/-- Block substitution (inflation) `σ[α₀, ..., α_{m-1}]`, replacing each position `i` of `σ` by a
consecutive interval of size `(α i).size` ordered internally as `α i` and mutually ordered as `σ`.
-/
def subst (σ : PatternPerm) (α : Fin σ.size → PatternPerm) : PatternPerm :=
  ofTuple
    (lt_of_lt_of_le (α ⟨0, σ.size_pos⟩).size_pos
      (Finset.single_le_sum (f := fun i ↦ (α i).size) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, σ.size_pos⟩ : Fin σ.size))))
    (fun x : Fin (∑ i : Fin σ.size, (α i).size) ↦
      let p := finSigmaFinEquiv.symm x
      toLex (σ.perm p.1, ((α p.1).perm p.2).val))
    (fun x y hxy ↦ by
      have hp := Prod.ext_iff.mp (toLex.injective hxy)
      have h1 : (finSigmaFinEquiv.symm x).1 = (finSigmaFinEquiv.symm y).1 :=
        σ.perm.injective hp.1
      have hs : finSigmaFinEquiv.symm x = finSigmaFinEquiv.symm y := by
        have hval := hp.2
        rcases hx : finSigmaFinEquiv.symm x with ⟨i, r⟩
        rcases hy : finSigmaFinEquiv.symm y with ⟨j, s⟩
        rw [hx, hy] at h1 hval
        dsimp only at h1 hval
        subst h1
        have h2 : r = s := (α i).perm.injective (Fin.ext hval)
        subst h2
        rfl
      exact finSigmaFinEquiv.symm.injective hs)

@[simp, grind =] theorem size_subst (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    (σ.subst α).size = ∑ i : Fin σ.size, (α i).size := rfl

/-- Canonical bijection between block-local pairs `(i, r)` and positions of `σ.subst α`. -/
def permSubstEquiv (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    (i : Fin σ.size) × Fin (α i).size ≃ Fin (σ.subst α).size :=
  finSigmaFinEquiv.trans (Fin.castOrderIso (size_subst σ α).symm).toEquiv

@[grind =] theorem val_permSubstEquiv (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (p : (i : Fin σ.size) × Fin (α i).size) :
    (permSubstEquiv σ α p).val = (finSigmaFinEquiv p).val := rfl

theorem permSubstEquiv_lt_iff {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    (a b : (i : Fin σ.size) × Fin (α i).size) :
    permSubstEquiv σ α a < permSubstEquiv σ α b ↔
      a.1 < b.1 ∨ (∃ _ : a.1 = b.1, a.2.val < b.2.val) := by
  change finSigmaFinEquiv a < finSigmaFinEquiv b ↔ _
  exact finSigmaFinEquiv_lt_iff a b

theorem permSubstEquiv_symm_lt_iff {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {x y : Fin (σ.subst α).size} :
    x < y ↔ ((permSubstEquiv σ α).symm x).1 < ((permSubstEquiv σ α).symm y).1 ∨
      (∃ _ : ((permSubstEquiv σ α).symm x).1 = ((permSubstEquiv σ α).symm y).1,
        ((permSubstEquiv σ α).symm x).2.val < ((permSubstEquiv σ α).symm y).2.val) := by
  conv_lhs =>
    rw [← (permSubstEquiv σ α).apply_symm_apply x, ← (permSubstEquiv σ α).apply_symm_apply y]
  exact permSubstEquiv_lt_iff _ _

/-- Value comparison in `σ.subst α` reduces to `σ` across distinct blocks and `α i` within a
single block. -/
theorem perm_subst_lt_iff (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (i j : Fin σ.size) (r : Fin (α i).size) (s : Fin (α j).size) :
    (σ.subst α).perm (permSubstEquiv σ α ⟨i, r⟩) < (σ.subst α).perm (permSubstEquiv σ α ⟨j, s⟩) ↔
      σ.perm i < σ.perm j ∨ (∃ _ : i = j, ((α i).perm r).val < ((α j).perm s).val) := by
  have hiso := isOrderIsomorphic_ofTuple
    (lt_of_lt_of_le (α ⟨0, σ.size_pos⟩).size_pos
      (Finset.single_le_sum (f := fun i ↦ (α i).size) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, σ.size_pos⟩ : Fin σ.size))))
    (fun x : Fin (∑ i : Fin σ.size, (α i).size) ↦
      let p := finSigmaFinEquiv.symm x
      toLex (σ.perm p.1, ((α p.1).perm p.2).val))
    (fun x y hxy ↦ by
      have hp := Prod.ext_iff.mp (toLex.injective hxy)
      have h1 : (finSigmaFinEquiv.symm x).1 = (finSigmaFinEquiv.symm y).1 :=
        σ.perm.injective hp.1
      have hs : finSigmaFinEquiv.symm x = finSigmaFinEquiv.symm y := by
        have hval := hp.2
        rcases hx : finSigmaFinEquiv.symm x with ⟨i, r⟩
        rcases hy : finSigmaFinEquiv.symm y with ⟨j, s⟩
        rw [hx, hy] at h1 hval
        dsimp only at h1 hval
        subst h1
        have h2 : r = s := (α i).perm.injective (Fin.ext hval)
        subst h2
        rfl
      exact finSigmaFinEquiv.symm.injective hs)
  refine (hiso (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨j, s⟩)).trans ?_
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Prod.Lex.toLex_lt_toLex]
  dsimp only
  constructor
  · rintro (hlt | ⟨heq, hval⟩)
    · exact Or.inl hlt
    · have hij : i = j := σ.perm.injective heq
      subst hij
      exact Or.inr ⟨rfl, hval⟩
  · rintro (hlt | ⟨hij, hval⟩)
    · exact Or.inl hlt
    · subst hij
      exact Or.inr ⟨rfl, hval⟩

/-- Cross-block value comparison in `σ.subst α`. -/
theorem perm_subst_lt_iff_of_ne {σ : PatternPerm} (α : Fin σ.size → PatternPerm)
    {i j : Fin σ.size} (hij : i ≠ j) (r : Fin (α i).size) (s : Fin (α j).size) :
    (σ.subst α).perm (permSubstEquiv σ α ⟨i, r⟩) < (σ.subst α).perm (permSubstEquiv σ α ⟨j, s⟩) ↔
      σ.perm i < σ.perm j := by
  rw [perm_subst_lt_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq hij, Or.inl⟩

/-- Intra-block value comparison in `σ.subst α`. -/
theorem perm_subst_lt_iff_same {σ : PatternPerm} (α : Fin σ.size → PatternPerm)
    (i : Fin σ.size) (r s : Fin (α i).size) :
    (σ.subst α).perm (permSubstEquiv σ α ⟨i, r⟩) < (σ.subst α).perm (permSubstEquiv σ α ⟨i, s⟩) ↔
      (α i).perm r < (α i).perm s := by
  rw [perm_subst_lt_iff]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ absurd hlt (lt_irrefl _)) fun ⟨_, hrs⟩ ↦ hrs,
    fun hrs ↦ Or.inr ⟨rfl, hrs⟩⟩

/-- The finset of positions in `σ.subst α` corresponding to block `i : Fin σ.size`. -/
def permSubstBlock (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (i : Fin σ.size) :
    Finset (Fin (σ.subst α).size) :=
  Finset.univ.map
    ⟨fun r : Fin (α i).size ↦ permSubstEquiv σ α ⟨i, r⟩, fun _ _ h ↦ by
      have hinj := (permSubstEquiv σ α).injective h
      exact eq_of_heq (Sigma.ext_iff.mp hinj).2⟩

@[simp, grind =] theorem mem_permSubstBlock {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {i : Fin σ.size} {x : Fin (σ.subst α).size} :
    x ∈ σ.permSubstBlock α i ↔ ((permSubstEquiv σ α).symm x).1 = i := by
  dsimp only [permSubstBlock]
  rw [Finset.mem_map]
  constructor
  · rintro ⟨r, _, hrx⟩
    have hrx' : permSubstEquiv σ α ⟨i, r⟩ = x := hrx
    rw [← hrx', Equiv.symm_apply_apply]
  · intro hi
    refine ⟨((permSubstEquiv σ α).symm x).2.cast (by rw [hi]), Finset.mem_univ _, ?_⟩
    have hs : (⟨i, ((permSubstEquiv σ α).symm x).2.cast (by rw [hi])⟩ :
        (j : Fin σ.size) × Fin (α j).size) = (permSubstEquiv σ α).symm x :=
      sigma_mk_cast_eq (fun j ↦ (α j).size) hi.symm _
    change permSubstEquiv σ α _ = x
    rw [hs, Equiv.apply_symm_apply]

theorem permSubstBlock_nonempty (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (i : Fin σ.size) :
    (σ.permSubstBlock α i).Nonempty :=
  ⟨permSubstEquiv σ α ⟨i, ⟨0, (α i).size_pos⟩⟩, mem_permSubstBlock.mpr (by
    rw [Equiv.symm_apply_apply])⟩

@[simp, grind =] theorem card_permSubstBlock (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (i : Fin σ.size) : (σ.permSubstBlock α i).card = (α i).size := by
  simp [permSubstBlock]

theorem pairwiseDisjoint_permSubstBlock (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    Pairwise (fun i j ↦ Disjoint (σ.permSubstBlock α i) (σ.permSubstBlock α j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((mem_permSubstBlock.mp hxi).symm.trans (mem_permSubstBlock.mp hxj))

theorem exists_mem_permSubstBlock (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (σ.subst α).size) : ∃ i : Fin σ.size, x ∈ σ.permSubstBlock α i :=
  ⟨((permSubstEquiv σ α).symm x).1, mem_permSubstBlock.mpr rfl⟩

/-- Restricting `σ.subst α` to its `i`-th block recovers `α i`. -/
theorem subperm_block_eq (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (i : Fin σ.size) :
    (σ.subst α).subperm (σ.permSubstBlock α i) (σ.permSubstBlock_nonempty α i) = α i := by
  let emb : Fin (α i).size ↪o Fin (σ.subst α).size :=
    OrderEmbedding.ofStrictMono (fun r : Fin (α i).size ↦ permSubstEquiv σ α ⟨i, r⟩)
      fun _ _ hrs ↦ (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hrs⟩)
  let pe : PatternEmbedding (α i) (σ.subst α) :=
    { toOrderEmbedding := emb
      orderIso_values r s := perm_subst_lt_iff_same α i r s }
  have himg : pe.img = σ.permSubstBlock α i := by
    ext x
    rw [PatternEmbedding.mem_img, permSubstBlock, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    rfl
  have hsub := subperm_img_eq pe
  simpa only [himg] using hsub

/-- Every substituted block permutation `α i` is contained in `σ.subst α`. -/
theorem le_subst_block (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (i : Fin σ.size) :
    α i ≤ σ.subst α :=
  (subperm_block_eq σ α i) ▸
    subperm_le (σ.subst α) (σ.permSubstBlock α i) (σ.permSubstBlock_nonempty α i)

/-- Any pattern contained in a block `α i` is contained in `σ.subst α`. -/
theorem le_subst_of_le_block {τ σ : PatternPerm} {α : Fin σ.size → PatternPerm} {i : Fin σ.size}
    (h : τ ≤ α i) : τ ≤ σ.subst α :=
  h.trans (le_subst_block σ α i)

/-- The outer pattern `σ` is always contained in `σ.subst α`. -/
theorem le_subst (σ : PatternPerm) (α : Fin σ.size → PatternPerm) : σ ≤ σ.subst α := by
  let emb : Fin σ.size ↪o Fin (σ.subst α).size :=
    OrderEmbedding.ofStrictMono (fun i ↦ permSubstEquiv σ α ⟨i, ⟨0, (α i).size_pos⟩⟩)
      fun _ _ hij ↦ (permSubstEquiv_lt_iff _ _).mpr (Or.inl hij)
  refine ⟨⟨emb, fun i j ↦ ?_⟩⟩
  by_cases hij : i = j
  · subst hij
    change (σ.subst α).perm (emb i) < (σ.subst α).perm (emb i) ↔ σ.perm i < σ.perm i
    exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact perm_subst_lt_iff_of_ne α hij _ _

/-- Any pattern `τ ≤ σ` is contained in `σ.subst α`. -/
theorem le_subst_of_le {τ σ : PatternPerm} (α : Fin σ.size → PatternPerm) (h : τ ≤ σ) :
    τ ≤ σ.subst α :=
  h.trans (le_subst σ α)

/-- Substitution is monotone in the outer pattern and block patterns along an embedding. -/
theorem subst_mono {σ₁ σ₂ : PatternPerm} {α₁ : Fin σ₁.size → PatternPerm}
    {α₂ : Fin σ₂.size → PatternPerm} (f : PatternEmbedding σ₁ σ₂)
    (hα : ∀ i : Fin σ₁.size, PatternEmbedding (α₁ i) (α₂ (f i))) :
    σ₁.subst α₁ ≤ σ₂.subst α₂ := by
  let pos : Fin (σ₁.subst α₁).size → Fin (σ₂.subst α₂).size := fun x ↦
    let p := (permSubstEquiv σ₁ α₁).symm x
    permSubstEquiv σ₂ α₂ ⟨f p.1, hα p.1 p.2⟩
  have hsm : StrictMono pos := fun x y hxy ↦ by
    dsimp only [pos]
    rw [permSubstEquiv_lt_iff]
    rcases permSubstEquiv_symm_lt_iff.mp hxy with hlt | ⟨heq, hval⟩
    · exact Or.inl (f.strictMono hlt)
    · refine Or.inr ⟨congrArg f heq, ?_⟩
      rcases hx : (permSubstEquiv σ₁ α₁).symm x with ⟨i, r⟩
      rcases hy : (permSubstEquiv σ₁ α₁).symm y with ⟨j, s⟩
      rw [hx, hy] at heq hval
      dsimp only at heq hval
      subst heq
      exact Fin.lt_def.mp ((hα i).strictMono (Fin.lt_def.mpr hval))
  refine ⟨⟨OrderEmbedding.ofStrictMono pos hsm, fun x y ↦ ?_⟩⟩
  change (σ₂.subst α₂).perm (pos x) < (σ₂.subst α₂).perm (pos y) ↔
    (σ₁.subst α₁).perm x < (σ₁.subst α₁).perm y
  rcases hx : (permSubstEquiv σ₁ α₁).symm x with ⟨i, r⟩
  rcases hy : (permSubstEquiv σ₁ α₁).symm y with ⟨j, s⟩
  have hx1 : x = permSubstEquiv σ₁ α₁ ⟨i, r⟩ := (Equiv.symm_apply_eq (permSubstEquiv σ₁ α₁)).mp hx
  have hy1 : y = permSubstEquiv σ₁ α₁ ⟨j, s⟩ := (Equiv.symm_apply_eq (permSubstEquiv σ₁ α₁)).mp hy
  have hpx : pos x = permSubstEquiv σ₂ α₂ ⟨f i, hα i r⟩ := by
    dsimp only [pos]; rw [hx]
  have hpy : pos y = permSubstEquiv σ₂ α₂ ⟨f j, hα j s⟩ := by
    dsimp only [pos]; rw [hy]
  rw [hpx, hpy]
  conv_rhs => rw [hx1, hy1]
  by_cases hij : i = j
  · subst hij
    rw [perm_subst_lt_iff_same, perm_subst_lt_iff_same]
    exact (hα i).perm_apply_lt_iff r s
  · have hfij : f i ≠ f j := fun heq ↦ hij (f.injective heq)
    rw [perm_subst_lt_iff_of_ne α₂ hfij, perm_subst_lt_iff_of_ne α₁ hij]
    exact f.perm_apply_lt_iff i j

/-- Substituting into the singleton permutation `perm1` returns the unique block permutation. -/
@[simp, grind =] theorem subst_perm1_left (α : Fin perm1.size → PatternPerm) :
    perm1.subst α = α ⟨0, perm1.size_pos⟩ := by
  let z0 : Fin perm1.size := ⟨0, perm1.size_pos⟩
  have hsz : (perm1.subst α).size = (α z0).size := by
    rw [size_subst]
    change (∑ i : Fin 1, (α i).size) = (α z0).size
    simp [z0]
  refine (ofTuple_eq_of_isOrderIsomorphic (α z0).size_pos (α z0).perm.injective
    hsz (fun r s ↦ ?_)).trans (ofTuple_perm (α z0))
  have hcast : ∀ t : Fin (α z0).size, t.cast hsz.symm = permSubstEquiv perm1 α ⟨z0, t⟩ := fun t ↦ by
    apply Fin.ext
    rw [Fin.val_cast, val_permSubstEquiv]
    change t.val = (finSigmaFinEquiv (n := fun i : Fin 1 ↦ (α i).size) ⟨0, t⟩).val
    rw [finSigmaFinEquiv_one]
  change (perm1.subst α).perm (r.cast hsz.symm) < (perm1.subst α).perm (s.cast hsz.symm) ↔
    (α z0).perm r < (α z0).perm s
  rw [hcast r, hcast s, perm_subst_lt_iff_same]

/-- Uniformly substituting `perm1` at every position of `σ` returns `σ`. -/
@[simp, grind =] theorem subst_unif (σ : PatternPerm) :
    σ.subst (fun _ ↦ perm1) = σ := by
  have hsz : (σ.subst (fun _ ↦ perm1)).size = σ.size := by
    rw [size_subst]
    simp [size_perm1]
  refine (ofTuple_eq_of_isOrderIsomorphic σ.size_pos σ.perm.injective
    hsz (fun i j ↦ ?_)).trans (ofTuple_perm σ)
  have hcast : ∀ k : Fin σ.size,
      k.cast hsz.symm = permSubstEquiv σ (fun _ ↦ perm1) ⟨k, ⟨0, perm1.size_pos⟩⟩ := fun k ↦ by
    apply Fin.ext
    rw [Fin.val_cast, val_permSubstEquiv, finSigmaFinEquiv_apply]
    dsimp only
    simp [size_perm1]
  change (σ.subst (fun _ ↦ perm1)).perm (i.cast hsz.symm) <
      (σ.subst (fun _ ↦ perm1)).perm (j.cast hsz.symm) ↔ σ.perm i < σ.perm j
  rw [hcast i, hcast j]
  by_cases hij : i = j
  · subst hij
    exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact perm_subst_lt_iff_of_ne (fun _ ↦ perm1) hij _ _

/-- Associativity of block substitution: substituting `β` into `σ.subst α` equals substituting
each `α i` by its corresponding sub-family of `β`. -/
theorem subst_subst (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (β : Fin (σ.subst α).size → PatternPerm) :
    (σ.subst α).subst β =
      σ.subst (fun i ↦ (α i).subst (fun r ↦ β (permSubstEquiv σ α ⟨i, r⟩))) := by
  let γ : Fin σ.size → PatternPerm := fun i ↦ (α i).subst (fun r ↦ β (permSubstEquiv σ α ⟨i, r⟩))
  have hsz : ((σ.subst α).subst β).size = (σ.subst γ).size := by
    calc
      ((σ.subst α).subst β).size = ∑ x : Fin (σ.subst α).size, (β x).size := rfl
      _ = ∑ p : (i : Fin σ.size) × Fin (α i).size, (β (permSubstEquiv σ α p)).size :=
        (Fintype.sum_equiv (permSubstEquiv σ α) (fun p ↦ (β (permSubstEquiv σ α p)).size)
          (fun x ↦ (β x).size) (fun _ ↦ rfl)).symm
      _ = ∑ i : Fin σ.size, ∑ r : Fin (α i).size, (β (permSubstEquiv σ α ⟨i, r⟩)).size :=
        Fintype.sum_sigma _
      _ = (σ.subst γ).size := rfl
  let idx (i : Fin σ.size) (r : Fin (α i).size)
      (u : Fin (β (permSubstEquiv σ α ⟨i, r⟩)).size) :
      Fin ((σ.subst α).subst β).size :=
    permSubstEquiv (σ.subst α) β ⟨permSubstEquiv σ α ⟨i, r⟩, u⟩
  let idxR (i : Fin σ.size) (r : Fin (α i).size)
      (u : Fin (β (permSubstEquiv σ α ⟨i, r⟩)).size) :
      Fin (σ.subst γ).size :=
    permSubstEquiv σ γ ⟨i, permSubstEquiv (α i) (fun r ↦ β (permSubstEquiv σ α ⟨i, r⟩)) ⟨r, u⟩⟩
  have hidx_bij : ∀ x : Fin ((σ.subst α).subst β).size,
      ∃ (i : Fin σ.size) (r : Fin (α i).size)
        (u : Fin (β (permSubstEquiv σ α ⟨i, r⟩)).size), idx i r u = x := by
    intro x
    rcases hx : (permSubstEquiv (σ.subst α) β).symm x with ⟨p, u⟩
    rcases hp : (permSubstEquiv σ α).symm p with ⟨i, r⟩
    have hp_eq : permSubstEquiv σ α ⟨i, r⟩ = p :=
      ((Equiv.symm_apply_eq (permSubstEquiv σ α)).mp hp).symm
    refine ⟨i, r, u.cast (by rw [hp_eq]), ?_⟩
    have hmk : (⟨permSubstEquiv σ α ⟨i, r⟩, u.cast (by rw [hp_eq])⟩ :
        (y : Fin (σ.subst α).size) × Fin (β y).size) = ⟨p, u⟩ :=
      sigma_mk_cast_eq (fun y ↦ (β y).size) hp_eq _
    dsimp only [idx]
    rw [hmk, ← hx, Equiv.apply_symm_apply]
  have hidx_lt : ∀ i₁ i₂ r₁ r₂ u₁ u₂,
      idx i₁ r₁ u₁ < idx i₂ r₂ u₂ ↔ idxR i₁ r₁ u₁ < idxR i₂ r₂ u₂ := by
    intro i₁ i₂ r₁ r₂ u₁ u₂
    dsimp only [idx, idxR]
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · have hl : permSubstEquiv σ α ⟨i₁, r₁⟩ < permSubstEquiv σ α ⟨i₂, r₂⟩ :=
        (permSubstEquiv_lt_iff _ _).mpr (Or.inl hi)
      exact ⟨fun _ ↦ (permSubstEquiv_lt_iff _ _).mpr (Or.inl hi),
        fun _ ↦ (permSubstEquiv_lt_iff _ _).mpr (Or.inl hl)⟩
    · rcases lt_trichotomy r₁ r₂ with hr | rfl | hr
      · have hl : permSubstEquiv σ α ⟨i₁, r₁⟩ < permSubstEquiv σ α ⟨i₁, r₂⟩ :=
          (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hr⟩)
        exact ⟨fun _ ↦ (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl,
          (permSubstEquiv_lt_iff _ _).mpr (Or.inl hr)⟩),
          fun _ ↦ (permSubstEquiv_lt_iff _ _).mpr (Or.inl hl)⟩
      · constructor
        · intro h
          rcases (permSubstEquiv_lt_iff _ _).mp h with hlt | ⟨_, hu⟩
          · exact absurd hlt (lt_irrefl _)
          · exact (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl,
              (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hu⟩)⟩)
        · intro h
          rcases (permSubstEquiv_lt_iff _ _).mp h with hlt | ⟨_, h2⟩
          · exact absurd hlt (lt_irrefl _)
          · rcases (permSubstEquiv_lt_iff _ _).mp h2 with hlt' | ⟨_, hu⟩
            · exact absurd hlt' (lt_irrefl _)
            · exact (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hu⟩)
      · have hgt : permSubstEquiv σ α ⟨i₁, r₂⟩ < permSubstEquiv σ α ⟨i₁, r₁⟩ :=
          (permSubstEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hr⟩)
        constructor
        · intro h
          rcases (permSubstEquiv_lt_iff _ _).mp h with hlt | ⟨heq, _⟩
          · exact absurd (hgt.trans hlt) (lt_irrefl _)
          · have : r₁ = r₂ := eq_of_heq (Sigma.ext_iff.mp ((permSubstEquiv σ α).injective heq)).2
            exact absurd this hr.ne'
        · intro h
          rcases (permSubstEquiv_lt_iff _ _).mp h with hlt | ⟨_, h2⟩
          · exact absurd hlt (lt_irrefl _)
          · rcases (permSubstEquiv_lt_iff _ _).mp h2 with hlt' | ⟨heq, _⟩
            · exact absurd (hr.trans hlt') (lt_irrefl _)
            · exact absurd heq hr.ne'
    · have hgt : permSubstEquiv σ α ⟨i₂, r₂⟩ < permSubstEquiv σ α ⟨i₁, r₁⟩ :=
        (permSubstEquiv_lt_iff _ _).mpr (Or.inl hi)
      constructor
      · intro h
        rcases (permSubstEquiv_lt_iff _ _).mp h with hlt | ⟨heq, _⟩
        · exact absurd (hgt.trans hlt) (lt_irrefl _)
        · have : i₁ = i₂ := (Sigma.ext_iff.mp ((permSubstEquiv σ α).injective heq)).1
          exact absurd this hi.ne'
      · intro h
        rcases (permSubstEquiv_lt_iff _ _).mp h with hlt | ⟨heq, _⟩
        · exact absurd (hi.trans hlt) (lt_irrefl _)
        · exact absurd heq hi.ne'
  have hidx_cast : ∀ i r u, (idx i r u).cast hsz = idxR i r u := by
    intro i r u
    let mapR : Fin ((σ.subst α).subst β).size → Fin (σ.subst γ).size := fun t ↦
      let p := (permSubstEquiv (σ.subst α) β).symm t
      let q := (permSubstEquiv σ α).symm p.1
      let hp_eq : permSubstEquiv σ α q = p.1 := Equiv.apply_symm_apply _ p.1
      idxR q.1 q.2 (p.2.cast (by rw [hp_eq]))
    have hmapR_aux : ∀ (i0 : Fin σ.size) (r0 : Fin (α i0).size) (p : Fin (σ.subst α).size)
        (q : (j : Fin σ.size) × Fin (α j).size)
        (hq_eq : permSubstEquiv σ α q = p) (hq : q = ⟨i0, r0⟩)
        (u0 : Fin (β p).size),
        idxR q.1 q.2 (u0.cast (by rw [hq_eq])) =
          idxR i0 r0 (u0.cast (by rw [← hq_eq, hq])) := by
      intro i0 r0 p q hq_eq hq u0
      subst hq
      rfl
    have hmapR_eq : ∀ i0 r0 u0, mapR (idx i0 r0 u0) = idxR i0 r0 u0 := by
      intro i0 r0 u0
      dsimp only [mapR, idx]
      rw [Equiv.symm_apply_apply]
      dsimp only
      have hq : (permSubstEquiv σ α).symm (permSubstEquiv σ α ⟨i0, r0⟩) = ⟨i0, r0⟩ :=
        Equiv.symm_apply_apply _ _
      exact hmapR_aux i0 r0 _ _ (Equiv.apply_symm_apply _ _) hq u0
    have hmapR_sm : StrictMono mapR := by
      intro x y hxy
      rcases hidx_bij x with ⟨i₁, r₁, u₁, rfl⟩
      rcases hidx_bij y with ⟨i₂, r₂, u₂, rfl⟩
      rw [hmapR_eq, hmapR_eq]
      exact (hidx_lt _ _ _ _ _ _).mp hxy
    have hcomp : StrictMono (fun t ↦ (mapR t).cast hsz.symm) := fun _ _ hab ↦ hmapR_sm hab
    have hx := congrArg (fun g : _ → _ ↦ g (idx i r u)) hcomp.eq_id
    change (mapR (idx i r u)).cast hsz.symm = idx i r u at hx
    rw [hmapR_eq] at hx
    exact Fin.ext (congrArg Fin.val hx).symm
  have hiso : IsOrderIsomorphic
      (fun t : Fin ((σ.subst α).subst β).size ↦ (σ.subst γ).perm (t.cast hsz))
      ((σ.subst α).subst β).perm := by
    intro x y
    rcases hidx_bij x with ⟨i₁, r₁, u₁, rfl⟩
    rcases hidx_bij y with ⟨i₂, r₂, u₂, rfl⟩
    change (σ.subst γ).perm ((idx i₁ r₁ u₁).cast hsz) <
        (σ.subst γ).perm ((idx i₂ r₂ u₂).cast hsz) ↔
      ((σ.subst α).subst β).perm (idx i₁ r₁ u₁) < ((σ.subst α).subst β).perm (idx i₂ r₂ u₂)
    rw [hidx_cast, hidx_cast]
    dsimp only [idx, idxR]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [perm_subst_lt_iff_same]
      by_cases hr : r₁ = r₂
      · subst hr
        rw [perm_subst_lt_iff_same, perm_subst_lt_iff_same]
      · have hne : permSubstEquiv σ α ⟨i₁, r₁⟩ ≠ permSubstEquiv σ α ⟨i₁, r₂⟩ := fun h ↦ by
          have hinj := (permSubstEquiv σ α).injective h
          exact hr (eq_of_heq (Sigma.ext_iff.mp hinj).2)
        rw [perm_subst_lt_iff_of_ne β hne, perm_subst_lt_iff_same,
          perm_subst_lt_iff_of_ne (fun r ↦ β (permSubstEquiv σ α ⟨i₁, r⟩)) hr]
    · have hne : permSubstEquiv σ α ⟨i₁, r₁⟩ ≠ permSubstEquiv σ α ⟨i₂, r₂⟩ := fun h ↦
        hi (Sigma.ext_iff.mp ((permSubstEquiv σ α).injective h)).1
      rw [perm_subst_lt_iff_of_ne γ hi, perm_subst_lt_iff_of_ne β hne,
        perm_subst_lt_iff_of_ne α hi]
  exact eq_of_size_eq hsz fun x ↦ by
    have hperm := IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      (p := Equiv.permCongr (Fin.castOrderIso hsz).symm.toEquiv (σ.subst γ).perm)
      (q := ((σ.subst α).subst β).perm) (fun a b ↦ by
        rw [Equiv.permCongr_apply, Equiv.permCongr_apply]
        change (Fin.castOrderIso hsz).symm ((σ.subst γ).perm (a.cast hsz)) <
            (Fin.castOrderIso hsz).symm ((σ.subst γ).perm (b.cast hsz)) ↔ _
        rw [(Fin.castOrderIso hsz).symm.lt_iff_lt]
        exact hiso a b)
    have hval := congrArg Fin.val (congrFun (congrArg DFunLike.coe hperm) x)
    change ((σ.subst γ).perm (x.cast hsz)).val = (((σ.subst α).subst β).perm x).val at hval
    exact hval.symm

/-- Any nonempty induced subpermutation of a block substitution `σ.subst α` is itself a block
substitution `(σ.subperm I hI).subst α'`, where `I` is the set of blocks hit by `S` and each
`α' u` is the induced subpermutation of `α (enumFinset I u)` on the entries of `S` inside that
block. -/
theorem subperm_subst_eq (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (S : Finset (Fin (σ.subst α).size)) (hS : S.Nonempty) :
    ∃ (I : Finset (Fin σ.size)) (hI : I.Nonempty) (α' : Fin (σ.subperm I hI).size → PatternPerm),
      (∀ u : Fin (σ.subperm I hI).size, α' u ≤ α (enumFinset I u)) ∧
      (σ.subst α).subperm S hS = (σ.subperm I hI).subst α' := by
  let I : Finset (Fin σ.size) := Finset.univ.filter fun i ↦ (S ∩ σ.permSubstBlock α i).Nonempty
  have hI : I.Nonempty := by
    rcases hS with ⟨x, hx⟩
    refine ⟨((permSubstEquiv σ α).symm x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_⟩⟩
    exact Finset.mem_inter.mpr ⟨hx, mem_permSubstBlock.mpr rfl⟩
  let σ' := σ.subperm I hI
  let blockSub (u : Fin σ'.size) : Finset (Fin (α (enumFinset I u)).size) :=
    Finset.univ.filter fun r ↦ permSubstEquiv σ α ⟨enumFinset I u, r⟩ ∈ S
  have hblockSub : ∀ u : Fin σ'.size, (blockSub u).Nonempty := fun u ↦ by
    have hu_mem : enumFinset I u ∈ I := enumFinset_mem I u
    rcases (Finset.mem_filter.mp hu_mem).2 with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
    have hfst : ((permSubstEquiv σ α).symm x).1 = enumFinset I u := mem_permSubstBlock.mp hxB
    let r : Fin (α (enumFinset I u)).size := ((permSubstEquiv σ α).symm x).2.cast (by rw [hfst])
    have hr_eq : permSubstEquiv σ α ⟨enumFinset I u, r⟩ = x := by
      have hs : (⟨enumFinset I u, r⟩ : (j : Fin σ.size) × Fin (α j).size) =
          (permSubstEquiv σ α).symm x := sigma_mk_cast_eq (fun j ↦ (α j).size) hfst.symm _
      rw [hs, Equiv.apply_symm_apply]
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_eq.symm ▸ hxS⟩⟩
  let α' : Fin σ'.size → PatternPerm := fun u ↦
    (α (enumFinset I u)).subperm (blockSub u) (hblockSub u)
  refine ⟨I, hI, α', fun u ↦ subperm_le _ _ _, ?_⟩
  let pos : Fin (σ'.subst α').size → Fin (σ.subst α).size := fun y ↦
    let p := (permSubstEquiv σ' α').symm y
    permSubstEquiv σ α ⟨enumFinset I p.1, enumFinset (blockSub p.1) p.2⟩
  have hsm : StrictMono pos := fun y₁ y₂ hy ↦ by
    dsimp only [pos]
    rw [permSubstEquiv_lt_iff]
    rcases permSubstEquiv_symm_lt_iff.mp hy with hlt | ⟨heq, hval⟩
    · exact Or.inl ((enumFinset I).strictMono hlt)
    · refine Or.inr ⟨congrArg (enumFinset I) heq, ?_⟩
      rcases hy₁ : (permSubstEquiv σ' α').symm y₁ with ⟨u₁, t₁⟩
      rcases hy₂ : (permSubstEquiv σ' α').symm y₂ with ⟨u₂, t₂⟩
      rw [hy₁, hy₂] at heq hval
      dsimp only at heq hval
      subst heq
      exact Fin.lt_def.mp ((enumFinset (blockSub u₁)).strictMono (Fin.lt_def.mpr hval))
  let pe : PatternEmbedding (σ'.subst α') (σ.subst α) :=
    { toOrderEmbedding := OrderEmbedding.ofStrictMono pos hsm
      orderIso_values y₁ y₂ := by
        change (σ.subst α).perm (pos y₁) < (σ.subst α).perm (pos y₂) ↔
          (σ'.subst α').perm y₁ < (σ'.subst α').perm y₂
        rcases hy₁ : (permSubstEquiv σ' α').symm y₁ with ⟨u₁, t₁⟩
        rcases hy₂ : (permSubstEquiv σ' α').symm y₂ with ⟨u₂, t₂⟩
        have hy11 : y₁ = permSubstEquiv σ' α' ⟨u₁, t₁⟩ :=
          (Equiv.symm_apply_eq (permSubstEquiv σ' α')).mp hy₁
        have hy21 : y₂ = permSubstEquiv σ' α' ⟨u₂, t₂⟩ :=
          (Equiv.symm_apply_eq (permSubstEquiv σ' α')).mp hy₂
        have hp1 : pos y₁ = permSubstEquiv σ α ⟨enumFinset I u₁, enumFinset (blockSub u₁) t₁⟩ := by
          dsimp only [pos]; rw [hy₁]
        have hp2 : pos y₂ = permSubstEquiv σ α ⟨enumFinset I u₂, enumFinset (blockSub u₂) t₂⟩ := by
          dsimp only [pos]; rw [hy₂]
        rw [hp1, hp2]
        conv_rhs => rw [hy11, hy21]
        by_cases hu : u₁ = u₂
        · subst hu
          rw [perm_subst_lt_iff_same, perm_subst_lt_iff_same]
          exact (isOrderIsomorphic_subperm (α (enumFinset I u₁)) (blockSub u₁)
            (hblockSub u₁) t₁ t₂).symm
        · have hne : enumFinset I u₁ ≠ enumFinset I u₂ := fun h ↦
            hu ((enumFinset I).injective h)
          rw [perm_subst_lt_iff_of_ne α hne, perm_subst_lt_iff_of_ne α' hu]
          exact (isOrderIsomorphic_subperm σ I hI u₁ u₂).symm }
  have himg : pe.img = S := by
    ext x
    rw [PatternEmbedding.mem_img]
    constructor
    · rintro ⟨y, rfl⟩
      change pos y ∈ S
      dsimp only [pos]
      exact (Finset.mem_filter.mp
        (enumFinset_mem (blockSub ((permSubstEquiv σ' α').symm y).1) _)).2
    · intro hxS
      have hxI : ((permSubstEquiv σ α).symm x).1 ∈ I :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x, Finset.mem_inter.mpr ⟨hxS, mem_permSubstBlock.mpr rfl⟩⟩
      have hx_mem :
          ((permSubstEquiv σ α).symm x).1 ∈ Finset.univ.map (enumFinset I).toEmbedding := by
        rw [map_univ_enumFinset]; exact hxI
      rcases Finset.mem_map.mp hx_mem with ⟨u, _, hu⟩
      change enumFinset I u = ((permSubstEquiv σ α).symm x).1 at hu
      let r : Fin (α (enumFinset I u)).size := ((permSubstEquiv σ α).symm x).2.cast (by rw [hu])
      have hr_eq : permSubstEquiv σ α ⟨enumFinset I u, r⟩ = x := by
        have hs : (⟨enumFinset I u, r⟩ : (j : Fin σ.size) × Fin (α j).size) =
            (permSubstEquiv σ α).symm x := sigma_mk_cast_eq (fun j ↦ (α j).size) hu _
        rw [hs, Equiv.apply_symm_apply]
      have hr_sub : r ∈ blockSub u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_eq.symm ▸ hxS⟩
      have hr_mem : r ∈ Finset.univ.map (enumFinset (blockSub u)).toEmbedding := by
        rw [map_univ_enumFinset]; exact hr_sub
      rcases Finset.mem_map.mp hr_mem with ⟨t, _, ht⟩
      refine ⟨permSubstEquiv σ' α' ⟨u, t⟩, ?_⟩
      change pos (permSubstEquiv σ' α' ⟨u, t⟩) = x
      dsimp only [pos]
      rw [Equiv.symm_apply_apply]
      dsimp only
      have hteq : enumFinset (blockSub u) t = r := ht
      rw [hteq, hr_eq]
  have hsub := subperm_img_eq pe
  have hcongr : (σ.subst α).subperm pe.img pe.img_nonempty = (σ.subst α).subperm S hS := by
    congr 1
  exact hsub.symm.trans hcongr |>.symm

end BlockSubstitution

section SimplePermutations

/-- A subset `I` of positions of `π` is a block interval if both `I` and its image `π.perm '' I`
are order intervals. -/
def IsBlockInterval (π : PatternPerm) (I : Set (Fin π.size)) : Prop :=
  (∀ a ∈ I, ∀ b ∈ I, ∀ x, a ≤ x → x ≤ b → x ∈ I) ∧
    (∀ a ∈ π.perm '' I, ∀ b ∈ π.perm '' I, ∀ y, a ≤ y → y ≤ b → y ∈ π.perm '' I)

theorem isBlockInterval_def (π : PatternPerm) (I : Set (Fin π.size)) :
    π.IsBlockInterval I ↔
      (∀ a ∈ I, ∀ b ∈ I, ∀ x, a ≤ x → x ≤ b → x ∈ I) ∧
        (∀ a ∈ π.perm '' I, ∀ b ∈ π.perm '' I, ∀ y, a ≤ y → y ≤ b → y ∈ π.perm '' I) := Iff.rfl

theorem isBlockInterval_empty (π : PatternPerm) : π.IsBlockInterval ∅ :=
  ⟨fun _ ha ↦ ha.elim, fun _ ⟨_, ha, _⟩ ↦ ha.elim⟩

theorem isBlockInterval_singleton (π : PatternPerm) (i : Fin π.size) :
    π.IsBlockInterval ({i} : Set (Fin π.size)) := by
  refine ⟨fun a ha b hb x hax hxb ↦ ?_, fun a ha b hb y hay hyb ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at ha hb ⊢
    subst ha hb; exact le_antisymm hxb hax
  · simp only [Set.image_singleton, Set.mem_singleton_iff] at ha hb ⊢
    subst ha hb; exact le_antisymm hyb hay

theorem isBlockInterval_univ (π : PatternPerm) : π.IsBlockInterval Set.univ :=
  ⟨fun _ _ _ _ _ _ _ ↦ Set.mem_univ _,
    fun _ _ _ _ y _ _ ↦ ⟨π.perm.symm y, Set.mem_univ _, by simp⟩⟩

theorem isBlockInterval_permSubstBlock (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (k : Fin σ.size) : (σ.subst α).IsBlockInterval ((σ.permSubstBlock α k : Finset _) : Set _) := by
  refine ⟨fun a ha b hb x hax hxb ↦ ?_, fun y₁ hy₁ y₂ hy₂ y hy1 hy2 ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_permSubstBlock] at ha hb ⊢
    rcases eq_or_lt_of_le hax with rfl | hax'
    · exact ha
    · rcases eq_or_lt_of_le hxb with rfl | hxb'
      · exact hb
      · have hax1 : ((permSubstEquiv σ α).symm a).1 ≤ ((permSubstEquiv σ α).symm x).1 := by
          have h := permSubstEquiv_symm_lt_iff.mp hax'
          rcases h with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        have hxb1 : ((permSubstEquiv σ α).symm x).1 ≤ ((permSubstEquiv σ α).symm b).1 := by
          have h := permSubstEquiv_symm_lt_iff.mp hxb'
          rcases h with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        rw [ha] at hax1; rw [hb] at hxb1
        exact le_antisymm hxb1 hax1
  · rcases hy₁ with ⟨a, ha, rfl⟩
    rcases hy₂ with ⟨b, hb, rfl⟩
    obtain ⟨x, rfl⟩ := (σ.subst α).perm.surjective y
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_coe, mem_permSubstBlock] at ha hb ⊢
    by_contra hxne
    have hxa : x ≠ a := fun h ↦ hxne (h ▸ ha)
    have hxb : x ≠ b := fun h ↦ hxne (h ▸ hb)
    have hy1' : (σ.subst α).perm a < (σ.subst α).perm x :=
      lt_of_le_of_ne hy1 fun h ↦ hxa ((σ.subst α).perm.injective h).symm
    have hy2' : (σ.subst α).perm x < (σ.subst α).perm b :=
      lt_of_le_of_ne hy2 fun h ↦ hxb ((σ.subst α).perm.injective h)
    rcases hpa : (permSubstEquiv σ α).symm a with ⟨ia, ra⟩
    rcases hpb : (permSubstEquiv σ α).symm b with ⟨ib, rb⟩
    rcases hpx : (permSubstEquiv σ α).symm x with ⟨ix, rx⟩
    rw [hpa] at ha; rw [hpb] at hb; rw [hpx] at hxne
    dsimp only at ha hb hxne
    have ha0 : a = permSubstEquiv σ α ⟨k, ra.cast (by rw [ha])⟩ := by
      rw [← (permSubstEquiv σ α).apply_symm_apply a, hpa]
      exact congrArg (permSubstEquiv σ α)
        (sigma_mk_cast_eq (fun j ↦ (α j).size) ha.symm ra).symm
    have hb0 : b = permSubstEquiv σ α ⟨k, rb.cast (by rw [hb])⟩ := by
      rw [← (permSubstEquiv σ α).apply_symm_apply b, hpb]
      exact congrArg (permSubstEquiv σ α)
        (sigma_mk_cast_eq (fun j ↦ (α j).size) hb.symm rb).symm
    have hx0 : x = permSubstEquiv σ α ⟨ix, rx⟩ := (Equiv.symm_apply_eq (permSubstEquiv σ α)).mp hpx
    rw [ha0, hx0, perm_subst_lt_iff_of_ne α (Ne.symm hxne)] at hy1'
    rw [hx0, hb0, perm_subst_lt_iff_of_ne α hxne] at hy2'
    exact lt_irrefl _ (hy1'.trans hy2')

/-- A permutation `π` is simple if every block interval of size at least `2` equals `Finset.univ`.
-/
def IsSimplePerm (π : PatternPerm) : Prop :=
  ∀ I : Finset (Fin π.size), 2 ≤ I.card → π.IsBlockInterval (I : Set _) → I = Finset.univ

theorem isSimplePerm_def (π : PatternPerm) :
    π.IsSimplePerm ↔
      ∀ I : Finset (Fin π.size), 2 ≤ I.card → π.IsBlockInterval (I : Set _) → I = Finset.univ :=
  Iff.rfl

/-- Every permutation of size at most `2` is simple. -/
theorem IsSimplePerm.of_size_le_two {π : PatternPerm} (hsz : π.size ≤ 2) : π.IsSimplePerm := by
  intro I hcard _
  have hle : I.card ≤ Fintype.card (Fin π.size) := Finset.card_le_univ I
  have hsz' : Fintype.card (Fin π.size) ≤ 2 := by simpa using hsz
  exact Finset.eq_univ_of_card I (by omega)

theorem isSimplePerm_perm1 : perm1.IsSimplePerm := IsSimplePerm.of_size_le_two (by decide)

theorem isSimplePerm_perm12 : perm12.IsSimplePerm := IsSimplePerm.of_size_le_two (by decide)

theorem isSimplePerm_perm21 : perm21.IsSimplePerm := IsSimplePerm.of_size_le_two (by decide)

/-- Partition characterization of simplicity: any partition of `Fin π.size` into `m` pairwise
disjoint block intervals with `m < π.size` must have one part equal to `Finset.univ`. -/
theorem IsSimplePerm.eq_univ_of_partition {π : PatternPerm} (hπ : π.IsSimplePerm)
    {m : ℕ} (hm_lt : m < π.size)
    (P : Fin m → Finset (Fin π.size))
    (hcov : ∀ x : Fin π.size, ∃ k : Fin m, x ∈ P k)
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hblk : ∀ k : Fin m, π.IsBlockInterval (P k : Set _)) :
    ∃ k : Fin m, P k = Finset.univ := by
  have hbi : Finset.univ.biUnion P = Finset.univ := by
    ext x; simp [hcov x]
  have hsum : ∑ k : Fin m, (P k).card = π.size := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij), hbi, Finset.card_univ,
      Fintype.card_fin]
  have hlt : ∑ _k : Fin m, 1 < ∑ k : Fin m, (P k).card := by
    simpa [hsum] using hm_lt
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨k, hπ (P k) hk (hblk k)⟩

end SimplePermutations

section SubstitutionClosure

/-- A class `X : Set PatternPerm` is substitution-closed if substituting any family of members of
`X` into any member of `X` remains in `X`. -/
def IsPermSubstClosed (X : Set PatternPerm) : Prop :=
  ∀ σ ∈ X, ∀ α : Fin σ.size → PatternPerm, (∀ i, α i ∈ X) → σ.subst α ∈ X

theorem isPermSubstClosed_def (X : Set PatternPerm) :
    IsPermSubstClosed X ↔
      ∀ σ ∈ X, ∀ α : Fin σ.size → PatternPerm, (∀ i, α i ∈ X) → σ.subst α ∈ X := Iff.rfl

/-- Inductive relation defining the downward-closed substitution closure of `P`. -/
inductive PermSubstClosureRel (P : Set PatternPerm) : PatternPerm → Prop
  | perm1 : PermSubstClosureRel P perm1
  | subst_subperm {π σ : PatternPerm} (hπ : π ∈ P) (hσ : σ ≤ π)
      (α : Fin σ.size → PatternPerm) (hα : ∀ i, PermSubstClosureRel P (α i)) :
      PermSubstClosureRel P (σ.subst α)

/-- The downward-closed substitution closure of a generating set `P : Set PatternPerm`,
containing `perm1` and closed under substituting closure elements into arbitrary subpermutations
of elements of `P`. -/
def permSubstClosure (P : Set PatternPerm) : Set PatternPerm := {π | PermSubstClosureRel P π}

theorem mem_permSubstClosure_iff {P : Set PatternPerm} {π : PatternPerm} :
    π ∈ permSubstClosure P ↔ PermSubstClosureRel P π := Iff.rfl

theorem perm1_mem_permSubstClosure (P : Set PatternPerm) : perm1 ∈ permSubstClosure P :=
  PermSubstClosureRel.perm1

theorem mem_permSubstClosure_of_le_mem {P : Set PatternPerm} {π σ : PatternPerm}
    (hπ : π ∈ P) (hσ : σ ≤ π) : σ ∈ permSubstClosure P := by
  rw [mem_permSubstClosure_iff]
  simpa only [subst_unif] using
    PermSubstClosureRel.subst_subperm hπ hσ (fun _ ↦ perm1) (fun _ ↦ PermSubstClosureRel.perm1)

theorem mem_permSubstClosure_of_mem {P : Set PatternPerm} {π : PatternPerm} (hπ : π ∈ P) :
    π ∈ permSubstClosure P :=
  mem_permSubstClosure_of_le_mem hπ le_rfl

private lemma isPermSubstClosed_permSubstClosureRel {P : Set PatternPerm} {τ : PatternPerm}
    (hτ : PermSubstClosureRel P τ) :
    ∀ α : Fin τ.size → PatternPerm, (∀ i, α i ∈ permSubstClosure P) →
      PermSubstClosureRel P (τ.subst α) := by
  induction hτ with
  | perm1 =>
    intro α hα
    rw [subst_perm1_left]
    exact mem_permSubstClosure_iff.mp (hα ⟨0, perm1.size_pos⟩)
  | @subst_subperm π σ hπ hσ α _ ih =>
    intro β hβ
    rw [subst_subst]
    exact PermSubstClosureRel.subst_subperm hπ hσ _ fun i ↦
      ih i (fun r ↦ β (permSubstEquiv σ α ⟨i, r⟩)) fun r ↦ hβ _

/-- `permSubstClosure P` is substitution-closed. -/
theorem isPermSubstClosed_permSubstClosure (P : Set PatternPerm) :
    IsPermSubstClosed (permSubstClosure P) :=
  fun _ hτ α hα ↦ mem_permSubstClosure_iff.mpr
    (isPermSubstClosed_permSubstClosureRel (mem_permSubstClosure_iff.mp hτ) α hα)

private lemma downward_closed_permSubstClosureRel {P : Set PatternPerm} {τ : PatternPerm}
    (hτ : PermSubstClosureRel P τ) : ∀ {σ : PatternPerm}, σ ≤ τ → PermSubstClosureRel P σ := by
  induction hτ with
  | perm1 =>
    intro σ hστ
    have hsz : σ.size = 1 := le_antisymm (by simpa using size_le_of_le hστ) σ.size_pos
    rw [eq_perm1_of_size_eq_one hsz]
    exact PermSubstClosureRel.perm1
  | subst_subperm hπ hσ' α _ ih =>
    intro τ' hτ'
    rcases le_iff_exists_subperm.mp hτ' with ⟨S, hS, rfl⟩
    obtain ⟨I, hI, α', hα'_le, heq⟩ := subperm_subst_eq _ α S hS
    rw [heq]
    exact PermSubstClosureRel.subst_subperm hπ ((subperm_le _ I hI).trans hσ') α' fun u ↦
      ih (enumFinset I u) (hα'_le u)

/-- `permSubstClosure P` is closed downward under pattern containment. -/
theorem downward_closed_permSubstClosure {P : Set PatternPerm} {σ τ : PatternPerm}
    (hστ : σ ≤ τ) (hτ : τ ∈ permSubstClosure P) : σ ∈ permSubstClosure P :=
  downward_closed_permSubstClosureRel (mem_permSubstClosure_iff.mp hτ) hστ

private lemma permSubstClosureRel_subset_of_isPermSubstClosed {P X : Set PatternPerm}
    (h1 : perm1 ∈ X) (hP : P ⊆ X) (hdown : ∀ {σ τ}, σ ≤ τ → τ ∈ X → σ ∈ X)
    (hclosed : IsPermSubstClosed X) {τ : PatternPerm} (hτ : PermSubstClosureRel P τ) : τ ∈ X := by
  induction hτ with
  | perm1 => exact h1
  | subst_subperm hπ hσ α _ ih => exact hclosed _ (hdown hσ (hP hπ)) α ih

/-- Every downward-closed substitution-closed class containing `perm1` and `P` contains
`permSubstClosure P`. -/
theorem permSubstClosure_subset_of_isPermSubstClosed {P X : Set PatternPerm}
    (h1 : perm1 ∈ X) (hP : P ⊆ X) (hdown : ∀ {σ τ}, σ ≤ τ → τ ∈ X → σ ∈ X)
    (hclosed : IsPermSubstClosed X) : permSubstClosure P ⊆ X := fun _ hτ ↦
  permSubstClosureRel_subset_of_isPermSubstClosed
    h1 hP hdown hclosed (mem_permSubstClosure_iff.mp hτ)

private lemma size_le_of_isSimplePerm_of_permSubstClosureRel {P : Set PatternPerm} {d : ℕ}
    (hd : 1 ≤ d) (hP : ∀ π ∈ P, π.size ≤ d) {τ : PatternPerm} (hτ : PermSubstClosureRel P τ) :
    τ.IsSimplePerm → τ.size ≤ d := by
  induction hτ with
  | perm1 => intro _; exact hd
  | @subst_subperm π σ hπ hσ α _ ih =>
    intro hsimple
    by_cases hσ1 : σ.size = 1
    · have hσ_eq : σ = perm1 := eq_perm1_of_size_eq_one hσ1
      subst hσ_eq
      rw [subst_perm1_left] at hsimple ⊢
      exact ih ⟨0, perm1.size_pos⟩ hsimple
    · have hσ2 : 2 ≤ σ.size := by have := σ.size_pos; omega
      by_cases hlt : σ.size < (σ.subst α).size
      · obtain ⟨k, hk⟩ := hsimple.eq_univ_of_partition hlt (σ.permSubstBlock α)
          (exists_mem_permSubstBlock σ α) (pairwiseDisjoint_permSubstBlock σ α)
          (isBlockInterval_permSubstBlock σ α)
        have hj : ∃ j : Fin σ.size, j ≠ k := by
          let j0 : Fin σ.size := ⟨0, σ.size_pos⟩
          let j1 : Fin σ.size := ⟨1, by omega⟩
          by_cases h0 : j0 = k
          · refine ⟨j1, fun heq ↦ ?_⟩
            have h01 : j0.val = j1.val := congrArg Fin.val (h0.trans heq.symm)
            simp [j0, j1] at h01
          · exact ⟨j0, h0⟩
        rcases hj with ⟨j, hjk⟩
        rcases σ.permSubstBlock_nonempty α j with ⟨x, hxj⟩
        have hxk : x ∈ σ.permSubstBlock α k := hk.symm ▸ Finset.mem_univ x
        exact absurd (Finset.disjoint_left.mp (pairwiseDisjoint_permSubstBlock σ α hjk) hxj hxk) id
      · have hle : (σ.subst α).size ≤ σ.size := not_lt.mp hlt
        exact hle.trans ((size_le_of_le hσ).trans (hP π hπ))

/-- Any simple permutation in `permSubstClosure P` has size bounded by the maximum size in `P`. -/
theorem size_le_of_isSimplePerm_of_mem_permSubstClosure {P : Set PatternPerm} {d : ℕ} (hd : 1 ≤ d)
    (hP : ∀ π ∈ P, π.size ≤ d) {τ : PatternPerm} (hτ : τ ∈ permSubstClosure P)
    (hsimple : τ.IsSimplePerm) : τ.size ≤ d :=
  size_le_of_isSimplePerm_of_permSubstClosureRel hd hP (mem_permSubstClosure_iff.mp hτ) hsimple

end SubstitutionClosure

section InterleavingPattern

/-- Parity-interleaving pattern `(2d-1, 2d-3, ..., 1, 2d, 2d-2, ..., 2)` of length `2 * d`:
on `Fin (2 * d)`, `k < d ↦ 2 * (d - 1 - k)` and `d ≤ k ↦ 2 * (2 * d - 1 - k) + 1`. -/
def interleavingPattern (d : ℕ) (hd : 0 < d) : PatternPerm :=
  let toF : Fin (2 * d) → Fin (2 * d) := fun k ↦
    if hk : k.val < d then ⟨2 * (d - 1 - k.val), by omega⟩
    else ⟨2 * (2 * d - 1 - k.val) + 1, by have := k.isLt; omega⟩
  let invF : Fin (2 * d) → Fin (2 * d) := fun v ↦
    if hv : v.val % 2 = 0 then ⟨d - 1 - v.val / 2, by omega⟩
    else ⟨2 * d - 1 - v.val / 2, by have := v.isLt; omega⟩
  ofPerm (Nat.mul_pos (by decide) hd)
    { toFun := toF
      invFun := invF
      left_inv := fun k ↦ by
        dsimp only [toF, invF]
        split_ifs with hk hv hv
        · apply Fin.ext; dsimp only; omega
        · exfalso; dsimp only at hv; omega
        · exfalso; dsimp only at hv; omega
        · apply Fin.ext; dsimp only; have := k.isLt; omega
      right_inv := fun v ↦ by
        dsimp only [toF, invF]
        split_ifs with hv hk hk
        · apply Fin.ext; dsimp only; omega
        · exfalso; dsimp only at hk; omega
        · exfalso; dsimp only at hk; omega
        · apply Fin.ext; dsimp only; have := v.isLt; omega }

@[simp, grind =] theorem size_interleavingPattern (d : ℕ) (hd : 0 < d) :
    (interleavingPattern d hd).size = 2 * d := rfl

theorem val_perm_interleavingPattern_lt {d : ℕ} (hd : 0 < d)
    {k : Fin (interleavingPattern d hd).size} (hk : k.val < d) :
    ((interleavingPattern d hd).perm k).val = 2 * (d - 1 - k.val) := by
  have hk' : k.val < d := hk
  change (if hk0 : k.val < d then (⟨2 * (d - 1 - k.val), by omega⟩ : Fin (2 * d))
    else ⟨2 * (2 * d - 1 - k.val) + 1,
      by have := k.isLt; change k.val < 2 * d at this; omega⟩).val = 2 * (d - 1 - k.val)
  simp [hk']

theorem val_perm_interleavingPattern_ge {d : ℕ} (hd : 0 < d)
    {k : Fin (interleavingPattern d hd).size} (hk : d ≤ k.val) :
    ((interleavingPattern d hd).perm k).val = 2 * (2 * d - 1 - k.val) + 1 := by
  have hk' : ¬ k.val < d := Nat.not_lt_of_ge hk
  change (if hk0 : k.val < d then (⟨2 * (d - 1 - k.val), by omega⟩ : Fin (2 * d))
    else ⟨2 * (2 * d - 1 - k.val) + 1,
      by have := k.isLt; change k.val < 2 * d at this; omega⟩).val =
    2 * (2 * d - 1 - k.val) + 1
  simp [hk']

/-- For `d = 2`, the parity-interleaving pattern is `3142`. -/
theorem interleavingPattern_two : interleavingPattern 2 (by decide) = perm3142 := by decide

/-- For `d = 1`, the parity-interleaving pattern is `12`. -/
theorem interleavingPattern_one : interleavingPattern 1 zero_lt_one = perm12 := by decide

/-- The parity-interleaving pattern is simple for every `d ≥ 1`. -/
theorem isSimplePerm_interleavingPattern_pos {d : ℕ} (hd : 0 < d) :
    (interleavingPattern d hd).IsSimplePerm := by
  intro I hcard hblk
  have hpos_int := hblk.1
  have hval_int := hblk.2
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin (interleavingPattern d hd).size := I.min' hne
  let b : Fin (interleavingPattern d hd).size := I.max' hne
  have ha_mem : a ∈ I := Finset.min'_mem I hne
  have hb_mem : b ∈ I := Finset.max'_mem I hne
  have hab : a < b := by
    by_contra hle
    have hba : b ≤ a := not_lt.mp hle
    have heq : a = b := le_antisymm (Finset.min'_le I b hb_mem) hba
    have hsub : I ⊆ {a} := fun x hx ↦ Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' I x hx).trans heq.symm.le) (Finset.min'_le I x hx))
    have hle1 : I.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)
    omega
  have hab_val : a.val < b.val := Fin.lt_def.mp hab
  have hb_lt : b.val < 2 * d := b.isLt
  let a1 : Fin (interleavingPattern d hd).size := ⟨a.val + 1, by
    change a.val + 1 < 2 * d; omega⟩
  have ha1_mem : a1 ∈ I := hpos_int a ha_mem b hb_mem a1
    (Fin.le_def.mpr (by dsimp [a1]; omega)) (Fin.le_def.mpr (by dsimp [a1]; omega))
  by_cases hbd : b.val < d
  · exfalso
    let mid : Fin (interleavingPattern d hd).size := ⟨d + a.val + 1, by
      change d + a.val + 1 < 2 * d; omega⟩
    have ha_lt : a.val < d := hab_val.trans hbd
    have ha1_lt : a1.val < d := by dsimp [a1]; omega
    have hmid_ge : d ≤ mid.val := by dsimp [mid]; omega
    have hva : ((interleavingPattern d hd).perm a).val = 2 * (d - 1 - a.val) :=
      val_perm_interleavingPattern_lt hd ha_lt
    have hva1 : ((interleavingPattern d hd).perm a1).val = 2 * (d - 1 - a1.val) :=
      val_perm_interleavingPattern_lt hd ha1_lt
    have hvmid : ((interleavingPattern d hd).perm mid).val = 2 * (2 * d - 1 - mid.val) + 1 :=
      val_perm_interleavingPattern_ge hd hmid_ge
    have hle1 : (interleavingPattern d hd).perm a1 ≤ (interleavingPattern d hd).perm mid :=
      Fin.le_def.mpr (by rw [hva1, hvmid]; dsimp [a1, mid]; omega)
    have hle2 : (interleavingPattern d hd).perm mid ≤ (interleavingPattern d hd).perm a :=
      Fin.le_def.mpr (by rw [hvmid, hva]; dsimp [mid]; omega)
    obtain ⟨x, hxI, hxeq⟩ := hval_int ((interleavingPattern d hd).perm a1) ⟨a1, ha1_mem, rfl⟩
      ((interleavingPattern d hd).perm a) ⟨a, ha_mem, rfl⟩ ((interleavingPattern d hd).perm mid)
      hle1 hle2
    have hx_eq : x = mid := (interleavingPattern d hd).perm.injective hxeq
    have hx_le : x.val ≤ b.val := Fin.le_def.mp (Finset.le_max' I x hxI)
    rw [hx_eq] at hx_le
    dsimp [mid] at hx_le
    omega
  · by_cases had : d ≤ a.val
    · exfalso
      let mid : Fin (interleavingPattern d hd).size := ⟨a.val - d, by
        have ha_lt2 : a.val < 2 * d := a.isLt
        change a.val - d < 2 * d; omega⟩
      have ha1_ge : d ≤ a1.val := by dsimp [a1]; omega
      have hmid_lt : mid.val < d := by
        have ha_lt2 : a.val < 2 * d := a.isLt
        dsimp [mid]; omega
      have hva : ((interleavingPattern d hd).perm a).val = 2 * (2 * d - 1 - a.val) + 1 :=
        val_perm_interleavingPattern_ge hd had
      have hva1 : ((interleavingPattern d hd).perm a1).val = 2 * (2 * d - 1 - a1.val) + 1 :=
        val_perm_interleavingPattern_ge hd ha1_ge
      have hvmid : ((interleavingPattern d hd).perm mid).val = 2 * (d - 1 - mid.val) :=
        val_perm_interleavingPattern_lt hd hmid_lt
      have hle1 : (interleavingPattern d hd).perm a1 ≤ (interleavingPattern d hd).perm mid :=
        Fin.le_def.mpr (by rw [hva1, hvmid]; dsimp [a1, mid]; omega)
      have hle2 : (interleavingPattern d hd).perm mid ≤ (interleavingPattern d hd).perm a :=
        Fin.le_def.mpr (by rw [hvmid, hva]; dsimp [mid]; omega)
      obtain ⟨x, hxI, hxeq⟩ := hval_int ((interleavingPattern d hd).perm a1) ⟨a1, ha1_mem, rfl⟩
        ((interleavingPattern d hd).perm a) ⟨a, ha_mem, rfl⟩ ((interleavingPattern d hd).perm mid)
        hle1 hle2
      have hx_eq : x = mid := (interleavingPattern d hd).perm.injective hxeq
      have ha_le : a.val ≤ x.val := Fin.le_def.mp (Finset.min'_le I x hxI)
      rw [hx_eq] at ha_le
      dsimp [mid] at ha_le
      omega
    · have ha_lt : a.val < d := not_le.mp had
      have hb_ge : d ≤ b.val := not_lt.mp hbd
      let dm1 : Fin (interleavingPattern d hd).size := ⟨d - 1, by
        change d - 1 < 2 * d; omega⟩
      let d0 : Fin (interleavingPattern d hd).size := ⟨d, by
        change d < 2 * d; omega⟩
      have hdm1_mem : dm1 ∈ I := hpos_int a ha_mem b hb_mem dm1
        (Fin.le_def.mpr (by dsimp [dm1]; omega)) (Fin.le_def.mpr (by dsimp [dm1]; omega))
      have hd0_mem : d0 ∈ I := hpos_int a ha_mem b hb_mem d0
        (Fin.le_def.mpr (by dsimp [d0]; omega)) (Fin.le_def.mpr (by dsimp [d0]; omega))
      have hmin : ((interleavingPattern d hd).perm dm1).val = 0 := by
        rw [val_perm_interleavingPattern_lt hd (by dsimp [dm1]; omega)]
        dsimp [dm1]; omega
      have hmax : ((interleavingPattern d hd).perm d0).val = 2 * d - 1 := by
        rw [val_perm_interleavingPattern_ge hd (by dsimp [d0]; omega)]
        dsimp [d0]; omega
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hx_lt2 : ((interleavingPattern d hd).perm x).val < 2 * d :=
        ((interleavingPattern d hd).perm x).isLt
      have hy := hval_int ((interleavingPattern d hd).perm dm1) ⟨dm1, hdm1_mem, rfl⟩
        ((interleavingPattern d hd).perm d0) ⟨d0, hd0_mem, rfl⟩ ((interleavingPattern d hd).perm x)
        (Fin.le_def.mpr (by rw [hmin]; exact Nat.zero_le _))
        (Fin.le_def.mpr (by rw [hmax]; omega))
      rcases hy with ⟨z, hzI, hzeq⟩
      exact (interleavingPattern d hd).perm.injective hzeq ▸ hzI

/-- The parity-interleaving pattern is simple for every `d ≥ 2`. -/
theorem isSimplePerm_interleavingPattern {d : ℕ} (hd : 2 ≤ d) :
    (interleavingPattern d (by omega)).IsSimplePerm :=
  isSimplePerm_interleavingPattern_pos (by omega)

/-- For every `d ≥ 2`, the parity-interleaving pattern of length `2 * d` does not belong to the
substitution closure of any set of permutations of size at most `d`. -/
theorem not_mem_permSubstClosure_interleavingPattern {d : ℕ} (hd : 2 ≤ d)
    {P : Set PatternPerm} (hP : ∀ π ∈ P, π.size ≤ d) :
    interleavingPattern d (by omega) ∉ permSubstClosure P := by
  intro hmem
  have hle := size_le_of_isSimplePerm_of_mem_permSubstClosure (by omega : 1 ≤ d) hP hmem
    (isSimplePerm_interleavingPattern hd)
  rw [size_interleavingPattern] at hle
  omega

end InterleavingPattern

section Witnesses

/-- `123` is not simple: `{0, 1}` is a proper block interval of size `2`. -/
theorem not_isSimplePerm_perm123 : ¬ perm123.IsSimplePerm := by
  intro h
  let p0 : Fin perm123.size := ⟨0, by decide⟩
  let p1 : Fin perm123.size := ⟨1, by decide⟩
  let p2 : Fin perm123.size := ⟨2, by decide⟩
  have hblk : perm123.IsBlockInterval (({p0, p1} : Finset (Fin perm123.size)) : Set _) := by
    refine ⟨fun a ha b hb x hax hxb ↦ ?_, fun y₁ hy₁ y₂ hy₂ y hy1 hy2 ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb ⊢
      have hb_le : b.val ≤ 1 := by rcases hb with rfl | rfl <;> decide
      have hx_le : x.val ≤ 1 := (Fin.le_def.mp hxb).trans hb_le
      rcases Nat.le_or_eq_of_le_succ hx_le with hx0 | hx1
      · exact Or.inl (Fin.ext (Nat.eq_zero_of_le_zero hx0))
      · exact Or.inr (Fin.ext hx1)
    · rcases hy₁ with ⟨a, ha, rfl⟩
      rcases hy₂ with ⟨b, hb, rfl⟩
      obtain ⟨x, rfl⟩ := perm123.perm.surjective y
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb ⊢
      have hb_val : (perm123.perm b).val ≤ 1 := by rcases hb with rfl | rfl <;> decide
      have hx_val : (perm123.perm x).val ≤ 1 := (Fin.le_def.mp hy2).trans hb_val
      have hx_le : x.val ≤ 1 := by
        have hdec : ∀ y : Fin perm123.size, (perm123.perm y).val ≤ 1 → y.val ≤ 1 := by decide
        exact hdec x hx_val
      rcases Nat.le_or_eq_of_le_succ hx_le with hx0 | hx1
      · exact Or.inl (Fin.ext (Nat.eq_zero_of_le_zero hx0))
      · exact Or.inr (Fin.ext hx1)
  have huniv := h {p0, p1} (by decide) hblk
  have h2 : p2 ∈ ({p0, p1} : Finset (Fin perm123.size)) := huniv.symm ▸ Finset.mem_univ p2
  revert h2; decide

/-- `3412` is not simple: `{0, 1}` is a proper block interval of size `2`. -/
theorem not_isSimplePerm_perm3412 : ¬ perm3412.IsSimplePerm := by
  intro h
  let p0 : Fin perm3412.size := ⟨0, by decide⟩
  let p1 : Fin perm3412.size := ⟨1, by decide⟩
  let p2 : Fin perm3412.size := ⟨2, by decide⟩
  have hblk : perm3412.IsBlockInterval (({p0, p1} : Finset (Fin perm3412.size)) : Set _) := by
    refine ⟨fun a ha b hb x hax hxb ↦ ?_, fun y₁ hy₁ y₂ hy₂ y hy1 hy2 ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb ⊢
      have hb_le : b.val ≤ 1 := by rcases hb with rfl | rfl <;> decide
      have hx_le : x.val ≤ 1 := (Fin.le_def.mp hxb).trans hb_le
      rcases Nat.le_or_eq_of_le_succ hx_le with hx0 | hx1
      · exact Or.inl (Fin.ext (Nat.eq_zero_of_le_zero hx0))
      · exact Or.inr (Fin.ext hx1)
    · rcases hy₁ with ⟨a, ha, rfl⟩
      rcases hy₂ with ⟨b, hb, rfl⟩
      obtain ⟨x, rfl⟩ := perm3412.perm.surjective y
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb ⊢
      have ha_val : 2 ≤ (perm3412.perm a).val := by rcases ha with rfl | rfl <;> decide
      have hx_val : 2 ≤ (perm3412.perm x).val := ha_val.trans (Fin.le_def.mp hy1)
      have hx_le : x.val ≤ 1 := by
        by_contra hgt
        have hlt : x.val = 2 ∨ x.val = 3 := by
          have := x.isLt; change x.val < 4 at this; omega
        rcases hlt with h2 | h3
        · have hx2 : x = ⟨2, by decide⟩ := Fin.ext h2
          rw [hx2] at hx_val
          have hbad : (perm3412.perm ⟨2, by decide⟩).val = 0 := by decide
          rw [hbad] at hx_val
          omega
        · have hx3 : x = ⟨3, by decide⟩ := Fin.ext h3
          rw [hx3] at hx_val
          have hbad : (perm3412.perm ⟨3, by decide⟩).val = 1 := by decide
          rw [hbad] at hx_val
          omega
      rcases Nat.le_or_eq_of_le_succ hx_le with hx0 | hx1
      · exact Or.inl (Fin.ext (Nat.eq_zero_of_le_zero hx0))
      · exact Or.inr (Fin.ext hx1)
  have huniv := h {p0, p1} (by decide) hblk
  have h2 : p2 ∈ ({p0, p1} : Finset (Fin perm3412.size)) := huniv.symm ▸ Finset.mem_univ p2
  revert h2; decide

/-- `3142` is not in the substitution closure of `{12, 21}` (whereas `12` is). -/
theorem perm3142_not_mem_permSubstClosure_pair :
    perm3142 ∉ permSubstClosure ({perm12, perm21} : Set PatternPerm) := by
  rw [← interleavingPattern_two]
  refine not_mem_permSubstClosure_interleavingPattern (by decide) fun π hπ ↦ ?_
  rcases hπ with rfl | rfl <;> decide

theorem perm12_mem_permSubstClosure_pair :
    perm12 ∈ permSubstClosure ({perm12, perm21} : Set PatternPerm) :=
  mem_permSubstClosure_of_mem (Or.inl rfl)

end Witnesses

end PatternPerm
