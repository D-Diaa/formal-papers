module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurgerMozesGrid

/-!
# Alternating-Local Grid Assembly (`BurgerMozesAlt`)

Builds the 2-generation of `alternatingGroup (X × Bool)` (`2 ≤ |X|`), the 3-block overlap lemma
`alt_le_of_overlap`, the permutation-pair complex `permPairComplex`, and the 3×3 overlap-free
alternating-local grid complex `altGridComplex`, proving evenness of all local permutations on
both trees.
-/

@[expose] public section

open SimpleGraph

namespace Group.BurgerMozes

/-- Multiplicative group isomorphism `Equiv.Perm α ≃* Equiv.Perm β` induced by `e : α ≃ β`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' σ τ := by
    apply Equiv.ext; intro b; simp [Equiv.permCongr_apply]

@[simp] lemma permCongrMulEquiv_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    permCongrMulEquiv e σ = e.permCongr σ := rfl

/-! ### 1. Three-Cycles, Two-Generation of `Alt(2m)`, and Three-Block Overlap -/

section AlternatingGen

/-- Explicit 3-cycle `a ↦ b ↦ c ↦ a`, defined as `Equiv.swap a b * Equiv.swap b c`. -/
def threeCycle {α : Type*} [DecidableEq α] (a b c : α) : Equiv.Perm α :=
  Equiv.swap a b * Equiv.swap b c

lemma threeCycle_apply_fst {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    threeCycle a b c a = b := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hab hac]

lemma threeCycle_apply_snd {α : Type*} [DecidableEq α] {a b c : α}
    (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c b = c := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]

lemma threeCycle_apply_trd {α : Type*} [DecidableEq α] {a b c : α} :
    threeCycle a b c c = a := by
  simp [threeCycle]

lemma threeCycle_apply_of_ne {α : Type*} [DecidableEq α] {a b c x : α}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : threeCycle a b c x = x := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]

lemma threeCycle_inv {α : Type*} [DecidableEq α] (a b c : α) :
    (threeCycle a b c)⁻¹ = threeCycle c b a := by
  rw [threeCycle, mul_inv_rev, Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_swap,
    Equiv.symm_swap, Equiv.swap_comm b c, Equiv.swap_comm a b]
  rfl

lemma threeCycle_cycle {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle b c a = threeCycle a b c := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [threeCycle_apply_trd, threeCycle_apply_fst hab hac]
  · by_cases hxb : x = b
    · subst hxb
      rw [threeCycle_apply_fst hbc (Ne.symm hab), threeCycle_apply_snd hbc hac]
    · by_cases hxc : x = c
      · subst hxc
        rw [threeCycle_apply_snd (Ne.symm hac) (Ne.symm hab), threeCycle_apply_trd]
      · rw [threeCycle_apply_of_ne hxb hxc hxa, threeCycle_apply_of_ne hxa hxb hxc]

lemma threeCycle_cycle_right {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle c a b = threeCycle a b c :=
  (threeCycle_cycle hbc (Ne.symm hac) (Ne.symm hab)).trans (threeCycle_cycle hab hbc hac)

lemma threeCycle_mem_of_rev {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    {a b c : α} (h : threeCycle a b c ∈ H) : threeCycle c b a ∈ H :=
  threeCycle_inv a b c ▸ inv_mem h

lemma threeCycle_mem_of_cycle {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h : threeCycle a b c ∈ H) : threeCycle b c a ∈ H :=
  (threeCycle_cycle hab hbc hac).symm ▸ h

lemma threeCycle_mem_of_cycle_right {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h : threeCycle a b c ∈ H) : threeCycle c a b ∈ H :=
  (threeCycle_cycle_right hab hbc hac).symm ▸ h

lemma threeCycle_conj {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a b c : α) :
    σ * threeCycle a b c * σ⁻¹ = threeCycle (σ a) (σ b) (σ c) := by
  have hswap : ∀ x y : α, σ * Equiv.swap x y * σ⁻¹ = Equiv.swap (σ x) (σ y) := by
    intro x y
    apply Equiv.ext
    intro z
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    by_cases h1 : z = σ x
    · subst h1; simp
    · by_cases h2 : z = σ y
      · subst h2; simp
      · have h1' : σ.symm z ≠ x := fun h ↦ h1 (by rw [← h, σ.apply_symm_apply])
        have h2' : σ.symm z ≠ y := fun h ↦ h2 (by rw [← h, σ.apply_symm_apply])
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', σ.apply_symm_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
  calc σ * threeCycle a b c * σ⁻¹
      = (σ * Equiv.swap a b * σ⁻¹) * (σ * Equiv.swap b c * σ⁻¹) := by
          simp [threeCycle, mul_assoc]
    _ = threeCycle (σ a) (σ b) (σ c) := by rw [hswap, hswap]; rfl

lemma threeCycle_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) : threeCycle a b c ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, threeCycle, map_mul, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap hbc]
  rfl

lemma threeCycle_of_step {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    {u a b c : α} (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hab : a ≠ b) (hac : a ≠ c)
    (h1 : threeCycle u a b ∈ H) (h2 : threeCycle u b c ∈ H) :
    threeCycle u a c ∈ H := by
  have hconj : (threeCycle u b c)⁻¹ * threeCycle u a b * threeCycle u b c ∈ H :=
    mul_mem (mul_mem (inv_mem h2) h1) h2
  have hinv_eq : (threeCycle u b c)⁻¹ = threeCycle c b u := threeCycle_inv u b c
  have hact : (threeCycle u b c)⁻¹ * threeCycle u a b * ((threeCycle u b c)⁻¹)⁻¹ =
      threeCycle ((threeCycle u b c)⁻¹ u) ((threeCycle u b c)⁻¹ a) ((threeCycle u b c)⁻¹ b) :=
    threeCycle_conj (threeCycle u b c)⁻¹ u a b
  rw [inv_inv, hinv_eq] at hact
  have hu' : threeCycle c b u u = c := threeCycle_apply_trd
  have ha' : threeCycle c b u a = a :=
    threeCycle_apply_of_ne hac hab (Ne.symm hua)
  have hb' : threeCycle c b u b = u :=
    threeCycle_apply_snd (Ne.symm hub) (Ne.symm huc)
  rw [hu', ha', hb'] at hact
  rw [hinv_eq, hact] at hconj
  exact threeCycle_mem_of_rev hconj

lemma threeCycle_of_base {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    {u x y z : α} (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : threeCycle u x y ∈ H) (h2 : threeCycle u y z ∈ H) :
    threeCycle x y z ∈ H := by
  have hconj : threeCycle u y z * threeCycle u x y * (threeCycle u y z)⁻¹ ∈ H :=
    mul_mem (mul_mem h2 h1) (inv_mem h2)
  rw [threeCycle_conj] at hconj
  have hu' : threeCycle u y z u = y := threeCycle_apply_fst huy huz
  have hx' : threeCycle u y z x = x :=
    threeCycle_apply_of_ne (Ne.symm hux) hxy hxz
  have hy' : threeCycle u y z y = z := threeCycle_apply_snd hyz huz
  rw [hu', hx', hy'] at hconj
  have hrev : threeCycle z x y ∈ H := threeCycle_mem_of_rev hconj
  rwa [threeCycle_cycle_right hxy hyz hxz] at hrev

/-- Product of adjacent swaps `(1 2)(2 3)⋯(k, k+1)` on `Fin n`, forming the `(k+1)`-cycle
`(1, 2, ..., k+1)` fixing `0` and all `j > k + 1`. -/
def shiftProd {n : ℕ} : (k : ℕ) → k + 1 < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | k + 1, hk => shiftProd k (by omega) * Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩

lemma shiftProd_sign {n : ℕ} : ∀ (k : ℕ) (hk : k + 1 < n),
    Equiv.Perm.sign (shiftProd k hk) = (-1 : ℤˣ) ^ k
  | 0, _ => by simp [shiftProd]
  | k + 1, hk => by
    rw [shiftProd, map_mul, shiftProd_sign k (by omega),
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
      pow_succ]

lemma shiftProd_zero {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k + 1 < n), shiftProd k hk ⟨0, hn⟩ = ⟨0, hn⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [shiftProd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    exact shiftProd_zero hn k (by omega)

lemma shiftProd_gt {n : ℕ} :
    ∀ (k : ℕ) (hk : k + 1 < n) (j : Fin n), k + 1 < j.val → shiftProd k hk j = j
  | 0, _, _, _ => rfl
  | k + 1, hk, j, hj => by
    rw [shiftProd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    exact shiftProd_gt k (by omega) j (by omega)

lemma shiftProd_step {n : ℕ} :
    ∀ (k : ℕ) (hk : k + 1 < n) (j : ℕ) (_ : 1 ≤ j) (hjk : j ≤ k),
      shiftProd k hk ⟨j, by omega⟩ = ⟨j + 1, by omega⟩
  | 0, _, _, hj1, hjk => by omega
  | k + 1, hk, j, hj1, hjk => by
    by_cases hjeq : j = k + 1
    · subst hjeq
      rw [shiftProd, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact shiftProd_gt k (by omega) ⟨k + 2, hk⟩ (by dsimp; omega)
    · rw [shiftProd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      exact shiftProd_step k (by omega) j hj1 (by omega)

/-- For every even `n = 2 * m ≥ 4`, `alternatingGroup (Fin (2 * m))` is generated by two even
permutations: the 3-cycle `(0 1 2)` and the `(2m-1)`-cycle `(1 2 ⋯ 2m-1)`. -/
theorem exists_two_gen_alternatingGroup_fin_two_mul {m : ℕ} (hm : 2 ≤ m) :
    ∃ g₁ g₂ : Equiv.Perm (Fin (2 * m)),
      g₁ ∈ alternatingGroup (Fin (2 * m)) ∧
      g₂ ∈ alternatingGroup (Fin (2 * m)) ∧
      Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin (2 * m)))) =
        alternatingGroup (Fin (2 * m)) := by
  let n : ℕ := 2 * m
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  let g₁ : Equiv.Perm (Fin n) := threeCycle p0 p1 p2
  let g₂ : Equiv.Perm (Fin n) := shiftProd (n - 2) (by omega)
  have hg₁_alt : g₁ ∈ alternatingGroup (Fin n) :=
    threeCycle_mem_alt (by intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [p1, p2] at this; omega)
  have hg₂_alt : g₂ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, shiftProd_sign]
    have heven : n - 2 = 2 * (m - 1) := by omega
    rw [heven, pow_mul]
    simp
  refine ⟨g₁, g₂, hg₁_alt, hg₂_alt, ?_⟩
  let H := Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin n)))
  have hg₁H : g₁ ∈ H := Subgroup.subset_closure (Set.mem_insert g₁ _)
  have hg₂H : g₂ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem g₁ (Set.mem_singleton g₂))
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hg₁_alt
    · rw [Set.mem_singleton_iff.mp hx]; exact hg₂_alt
  · rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    have hpow0 : ∀ d : ℕ, (g₂ ^ d) p0 = p0 := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        exact shiftProd_zero (by omega) (n - 2) (by omega)
    have hpow : ∀ (d : ℕ) (j : ℕ) (hj1 : 1 ≤ j) (hd : j + d < n),
        (g₂ ^ d) ⟨j, by omega⟩ = ⟨j + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro j _ _; simp
      | succ d ih =>
        intro j hj1 hd
        rw [pow_succ', Equiv.Perm.mul_apply, ih j hj1 (by omega)]
        simpa [Nat.add_assoc] using shiftProd_step (n - 2) (by omega) (j + d) (by omega) (by omega)
    have hadj : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        threeCycle p0 ⟨i, by omega⟩ ⟨i + 1, hi2⟩ ∈ H := by
      intro i hi1 hi2
      have hconj : g₂ ^ (i - 1) * g₁ * (g₂ ^ (i - 1))⁻¹ ∈ H :=
        mul_mem (mul_mem (pow_mem hg₂H _) hg₁H) (inv_mem (pow_mem hg₂H _))
      rw [threeCycle_conj, hpow0] at hconj
      have h1 : (g₂ ^ (i - 1)) p1 = ⟨i, by omega⟩ := by
        simpa [p1, Nat.add_sub_of_le hi1] using hpow (i - 1) 1 le_rfl (by omega)
      have h2 : (g₂ ^ (i - 1)) p2 = ⟨i + 1, hi2⟩ := by
        have heq : 2 + (i - 1) = i + 1 := by omega
        simpa [p2, heq] using hpow (i - 1) 2 (by omega) (by omega)
      rwa [h1, h2] at hconj
    have hlt : ∀ (d : ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hid : i + d + 1 < n),
        threeCycle p0 ⟨i, by omega⟩ ⟨i + d + 1, hid⟩ ∈ H := by
      intro d
      induction d with
      | zero =>
        intro i hi1 hi2
        exact hadj i hi1 hi2
      | succ d ih =>
        intro i hi1 hid
        have hprev := ih i hi1 (by omega)
        have hstep := hadj (i + d + 1) (by omega) (by omega)
        exact threeCycle_of_step
          (by intro h; have := congrArg Fin.val h; dsimp [p0] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [p0] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [p0] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          hprev hstep
    have hzero : ∀ (a b : Fin n), a ≠ p0 → b ≠ p0 → a ≠ b → threeCycle p0 a b ∈ H := by
      intro a b ha hb hab
      have ha1 : 1 ≤ a.val := by
        rcases a with ⟨av, _⟩; exact Nat.pos_of_ne_zero fun h ↦ ha (Fin.ext h)
      have hb1 : 1 ≤ b.val := by
        rcases b with ⟨bv, _⟩; exact Nat.pos_of_ne_zero fun h ↦ hb (Fin.ext h)
      by_cases hltab : a.val < b.val
      · have heq : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
        exact hlt (b.val - a.val - 1) a.val ha1 (by omega)
      · have hltba : b.val < a.val := by
          have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
          omega
        have heq : a = ⟨b.val + (a.val - b.val - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hba : threeCycle p0 b a ∈ H := by
          rw [heq]
          exact hlt (a.val - b.val - 1) b.val hb1 (by omega)
        exact threeCycle_mem_of_cycle_right hab hb ha (threeCycle_mem_of_rev hba)
    have hall : ∀ (x y z : Fin n), x ≠ y → y ≠ z → x ≠ z → threeCycle x y z ∈ H := by
      intro x y z hxy hyz hxz
      by_cases hx : x = p0
      · subst hx; exact hzero y z (Ne.symm hxy) (Ne.symm hxz) hyz
      · by_cases hy : y = p0
        · subst hy
          exact threeCycle_mem_of_cycle_right hyz (Ne.symm hxz) (Ne.symm hxy)
            (hzero z x (Ne.symm hyz) hx (Ne.symm hxz))
        · by_cases hz : z = p0
          · subst hz
            exact threeCycle_mem_of_cycle (Ne.symm hx) hxy (Ne.symm hy)
              (hzero x y hx hy hxy)
          · exact threeCycle_of_base (Ne.symm hx) (Ne.symm hy) (Ne.symm hz) hxy hxz hyz
              (hzero x y hx hy hxy) (hzero y z hy hz hyz)
    intro σ hσ
    have hsupp : σ.support.Nonempty := by
      rw [← Finset.card_pos, hσ.card_support]
      omega
    rcases hsupp with ⟨a, ha⟩
    have hnodup := hσ.nodup_iff_mem_support.mpr ha
    have heq := hσ.eq_swap_mul_swap_iff_mem_support.mpr ha
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    rcases hnodup with ⟨⟨h1, h2⟩, h3, _⟩
    rw [heq]
    exact hall a (σ a) (σ (σ a)) h1 h3 h2

/-- Transported 2-generation of `alternatingGroup (X × Bool)` for any finite `X` with `2 ≤ |X|`. -/
noncomputable def altGen {X : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X) :
    Fin 3 → Equiv.Perm (X × Bool) :=
  let e : X × Bool ≃ Fin (2 * Fintype.card X) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_bool, mul_comm])
  let h := exists_two_gen_alternatingGroup_fin_two_mul hX
  let g₁ := e.symm.permCongr (Classical.choose h)
  let g₂ := e.symm.permCongr (Classical.choose (Classical.choose_spec h))
  fun k ↦ match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => g₁
    | ⟨2, _⟩ => g₂

lemma altGen_zero {X : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X) :
    altGen hX 0 = 1 := rfl

lemma altGen_mem_alt {X : Type*} [Fintype X] [DecidableEq X] (hX : 2 ≤ Fintype.card X)
    (k : Fin 3) : altGen hX k ∈ alternatingGroup (X × Bool) := by
  let e : X × Bool ≃ Fin (2 * Fintype.card X) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_bool, mul_comm])
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_two_gen_alternatingGroup_fin_two_mul hX))
  fin_cases k
  · exact one_mem _
  · change e.symm.permCongr _ ∈ alternatingGroup (X × Bool)
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact (Equiv.Perm.mem_alternatingGroup).mp h.1
  · change e.symm.permCongr _ ∈ alternatingGroup (X × Bool)
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact (Equiv.Perm.mem_alternatingGroup).mp h.2.1

lemma closure_altGen_eq_alt {X : Type*} [Fintype X] [DecidableEq X] (hX : 2 ≤ Fintype.card X) :
    Subgroup.closure (Set.range (altGen hX)) = alternatingGroup (X × Bool) := by
  let e : X × Bool ≃ Fin (2 * Fintype.card X) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_bool, mul_comm])
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_two_gen_alternatingGroup_fin_two_mul hX))
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact altGen_mem_alt hX k
  · intro σ hσ
    have hσ' : e.permCongr σ ∈ alternatingGroup (Fin (2 * Fintype.card X)) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
      exact (Equiv.Perm.mem_alternatingGroup).mp hσ
    rw [← h.2.2] at hσ'
    let φ : Equiv.Perm (Fin (2 * Fintype.card X)) →* Equiv.Perm (X × Bool) :=
      (permCongrMulEquiv e.symm).toMonoidHom
    have hmap : φ (e.permCongr σ) = σ := by
      apply Equiv.ext; intro x; simp [φ]
    rw [← hmap]
    have hmem : φ (e.permCongr σ) ∈
        (Subgroup.closure ({Classical.choose (exists_two_gen_alternatingGroup_fin_two_mul hX),
          Classical.choose (Classical.choose_spec
            (exists_two_gen_alternatingGroup_fin_two_mul hX))} :
          Set (Equiv.Perm (Fin (2 * Fintype.card X))))).map φ :=
      ⟨e.permCongr σ, hσ', rfl⟩
    have hle : (Subgroup.closure
        ({Classical.choose (exists_two_gen_alternatingGroup_fin_two_mul hX),
          Classical.choose (Classical.choose_spec
            (exists_two_gen_alternatingGroup_fin_two_mul hX))} :
        Set (Equiv.Perm (Fin (2 * Fintype.card X))))).map φ ≤
        Subgroup.closure (Set.range (altGen hX)) := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact Subgroup.subset_closure ⟨(1 : Fin 3), rfl⟩
      · rw [Set.mem_singleton_iff.mp hx]
        exact Subgroup.subset_closure ⟨(2 : Fin 3), rfl⟩
    exact hle hmem

/-- Three-block overlap lemma: on `X₁ ⊕ X₂ ⊕ X₃` with `2 ≤ |X₁|`, the alternating subgroups
supported on `X₁ ⊕ X₃` and `X₁ ⊕ X₂` together generate `alternatingGroup (X₁ ⊕ X₂ ⊕ X₃)`. -/
theorem alt_le_of_overlap {X₁ X₂ X₃ : Type*}
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃]
    (hX₁ : 2 ≤ Fintype.card X₁)
    (H : Subgroup (Equiv.Perm (X₁ ⊕ X₂ ⊕ X₃)))
    (h12 : ∀ σ ∈ alternatingGroup (X₁ ⊕ X₂ ⊕ X₃), (∀ x : X₃, σ (Sum.inr (Sum.inr x)) =
      Sum.inr (Sum.inr x)) → σ ∈ H)
    (h13 : ∀ σ ∈ alternatingGroup (X₁ ⊕ X₂ ⊕ X₃), (∀ x : X₂, σ (Sum.inr (Sum.inl x)) =
      Sum.inr (Sum.inl x)) → σ ∈ H) :
    alternatingGroup (X₁ ⊕ X₂ ⊕ X₃) ≤ H := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  have hmem12 : ∀ {a b c : X₁ ⊕ X₂ ⊕ X₃}, a ≠ b → b ≠ c →
      (∀ x : X₃, a ≠ Sum.inr (Sum.inr x) ∧ b ≠ Sum.inr (Sum.inr x) ∧ c ≠ Sum.inr (Sum.inr x)) →
      threeCycle a b c ∈ H := fun hab hbc hne ↦
    h12 _ (threeCycle_mem_alt hab hbc) fun x ↦
      threeCycle_apply_of_ne (hne x).1.symm (hne x).2.1.symm (hne x).2.2.symm
  have hmem13 : ∀ {a b c : X₁ ⊕ X₂ ⊕ X₃}, a ≠ b → b ≠ c →
      (∀ x : X₂, a ≠ Sum.inr (Sum.inl x) ∧ b ≠ Sum.inr (Sum.inl x) ∧ c ≠ Sum.inr (Sum.inl x)) →
      threeCycle a b c ∈ H := fun hab hbc hne ↦
    h13 _ (threeCycle_mem_alt hab hbc) fun x ↦
      threeCycle_apply_of_ne (hne x).1.symm (hne x).2.1.symm (hne x).2.2.symm
  have hmix : ∀ (x₁ : X₁) (x₂ : X₂) (x₃ : X₃),
      threeCycle (Sum.inl x₁) (Sum.inr (Sum.inl x₂)) (Sum.inr (Sum.inr x₃)) ∈ H := by
    intro x₁ x₂ x₃
    have hex : ∃ u₁ : X₁, u₁ ≠ x₁ := by
      have hnt : Nontrivial X₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne x₁
    rcases hex with ⟨u₁, hu₁⟩
    let u : X₁ ⊕ X₂ ⊕ X₃ := Sum.inl u₁
    let a : X₁ ⊕ X₂ ⊕ X₃ := Sum.inl x₁
    let b : X₁ ⊕ X₂ ⊕ X₃ := Sum.inr (Sum.inl x₂)
    let c : X₁ ⊕ X₂ ⊕ X₃ := Sum.inr (Sum.inr x₃)
    have h1 : threeCycle u a b ∈ H := hmem12 (by simp [u, a, hu₁]) (by simp [a, b])
      (fun _ ↦ by simp [u, a, b])
    have h2 : threeCycle u a c ∈ H := hmem13 (by simp [u, a, hu₁]) (by simp [a, c])
      (fun _ ↦ by simp [u, a, c])
    have hconj : threeCycle u a c * (threeCycle u a b)⁻¹ * (threeCycle u a c)⁻¹ ∈ H :=
      mul_mem (mul_mem h2 (inv_mem h1)) (inv_mem h2)
    rw [threeCycle_inv, threeCycle_conj] at hconj
    have hb' : threeCycle u a c b = b :=
      threeCycle_apply_of_ne (by simp [u, b]) (by simp [a, b]) (by simp [c, b])
    have ha' : threeCycle u a c a = c :=
      threeCycle_apply_snd (by simp [a, c]) (by simp [u, c])
    have hu' : threeCycle u a c u = a :=
      threeCycle_apply_fst (by simp [u, a, hu₁]) (by simp [u, c])
    rw [hb', ha', hu'] at hconj
    have hcyc : threeCycle b c a = threeCycle a b c :=
      threeCycle_cycle (by simp [a, b]) (by simp [b, c]) (by simp [a, c])
    rwa [hcyc] at hconj
  have hmix_any : ∀ (a b c : X₁ ⊕ X₂ ⊕ X₃), a ≠ b → b ≠ c → a ≠ c → threeCycle a b c ∈ H := by
    have hneX₁ : Nonempty X₁ := Fintype.card_pos_iff.mp (by omega)
    let u₁ : X₁ := Classical.arbitrary X₁
    have h123 : ∀ (x₁ : X₁) (x₂ : X₂) (x₃ : X₃),
        threeCycle (Sum.inl x₁) (Sum.inr (Sum.inl x₂)) (Sum.inr (Sum.inr x₃)) ∈ H ∧
        threeCycle (Sum.inl x₁) (Sum.inr (Sum.inr x₃)) (Sum.inr (Sum.inl x₂)) ∈ H := by
      intro x₁ x₂ x₃
      refine ⟨hmix x₁ x₂ x₃, ?_⟩
      exact threeCycle_mem_of_cycle_right (by simp) (by simp) (by simp)
        (threeCycle_mem_of_rev (hmix x₁ x₂ x₃))
    have h223 : ∀ (x₂ y₂ : X₂) (x₃ : X₃), x₂ ≠ y₂ →
        threeCycle (Sum.inr (Sum.inl x₂)) (Sum.inr (Sum.inl y₂)) (Sum.inr (Sum.inr x₃)) ∈ H := by
      intro x₂ y₂ x₃ hxy
      exact threeCycle_of_base (u := Sum.inl u₁) (by simp) (by simp) (by simp)
        (by simp [hxy]) (by simp) (by simp)
        (hmem12 (by simp) (by simp [hxy]) fun _ ↦ by simp)
        (hmix u₁ y₂ x₃)
    have h332 : ∀ (x₃ y₃ : X₃) (x₂ : X₂), x₃ ≠ y₃ →
        threeCycle (Sum.inr (Sum.inr x₃)) (Sum.inr (Sum.inr y₃)) (Sum.inr (Sum.inl x₂)) ∈ H := by
      intro x₃ y₃ x₂ hxy
      exact threeCycle_of_base (u := Sum.inl u₁) (by simp) (by simp) (by simp)
        (by simp [hxy]) (by simp) (by simp)
        (hmem13 (by simp) (by simp [hxy]) fun _ ↦ by simp)
        (h123 u₁ x₂ y₃).2
    intro a b c hab hbc hac
    rcases a with a₁ | a₂ | a₃ <;> rcases b with b₁ | b₂ | b₃ <;> rcases c with c₁ | c₂ | c₃
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact hmem13 hab hbc fun _ ↦ by simp
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact hmix a₁ b₂ c₃
    · exact hmem13 hab hbc fun _ ↦ by simp
    · exact (h123 a₁ c₂ b₃).2
    · exact hmem13 hab hbc fun _ ↦ by simp
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact threeCycle_mem_of_cycle_right hbc (Ne.symm hac) (Ne.symm hab) (h123 b₁ a₂ c₃).2
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact hmem12 hab hbc fun _ ↦ by simp
    · exact h223 a₂ b₂ c₃ (by intro h; subst h; exact hab rfl)
    · exact threeCycle_mem_of_cycle (Ne.symm hac) hab (Ne.symm hbc) (hmix c₁ a₂ b₃)
    · exact threeCycle_mem_of_cycle (Ne.symm hac) hab (Ne.symm hbc)
        (h223 c₂ a₂ b₃ fun h ↦ hac (by rw [h]))
    · exact threeCycle_mem_of_cycle_right hbc (Ne.symm hac) (Ne.symm hab)
        (h332 b₃ c₃ a₂ fun h ↦ hbc (by rw [h]))
    · exact hmem13 hab hbc fun _ ↦ by simp
    · exact threeCycle_mem_of_cycle_right hbc (Ne.symm hac) (Ne.symm hab) (hmix b₁ c₂ a₃)
    · exact hmem13 hab hbc fun _ ↦ by simp
    · exact threeCycle_mem_of_cycle (Ne.symm hac) hab (Ne.symm hbc) (h123 c₁ b₂ a₃).2
    · exact threeCycle_mem_of_cycle_right hbc (Ne.symm hac) (Ne.symm hab)
        (h223 b₂ c₂ a₃ fun h ↦ hbc (by rw [h]))
    · exact threeCycle_mem_of_cycle (Ne.symm hac) hab (Ne.symm hbc)
        (h332 c₃ a₃ b₂ fun h ↦ hac (by rw [h]))
    · exact hmem13 hab hbc fun _ ↦ by simp
    · exact h332 a₃ b₃ c₂ fun h ↦ hab (by rw [h])
    · exact hmem13 hab hbc fun _ ↦ by simp
  intro σ hσ
  have hsupp : σ.support.Nonempty := by
    rw [← Finset.card_pos, hσ.card_support]
    omega
  rcases hsupp with ⟨a, ha⟩
  have hnodup := hσ.nodup_iff_mem_support.mpr ha
  have heq := hσ.eq_swap_mul_swap_iff_mem_support.mpr ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h1, h2⟩, h3, _⟩
  rw [heq]
  exact hmix_any a (σ a) (σ (σ a)) h1 h3 h2

end AlternatingGen

/-! ### 2. Permutation-Pair Complex (`permPairComplex`) -/

section PermPair

/-- Conjugation of `τ : Equiv.Perm (X × Bool)` by the orientation involution `invLetterPerm X`. -/
def conjInvLetter {X : Type*} (τ : Equiv.Perm (X × Bool)) : Equiv.Perm (X × Bool) :=
  invLetterPerm X * τ * invLetterPerm X

lemma conjInvLetter_apply {X : Type*} (τ : Equiv.Perm (X × Bool)) (a : X × Bool) :
    conjInvLetter τ a = invLetter (τ (invLetter a)) := rfl

lemma conjInvLetter_inv {X : Type*} (τ : Equiv.Perm (X × Bool)) :
    (conjInvLetter τ)⁻¹ = conjInvLetter τ⁻¹ := by
  have hinv : (invLetterPerm X)⁻¹ = invLetterPerm X := Equiv.ext fun _ ↦ rfl
  simp [conjInvLetter, hinv, mul_assoc]

lemma conjInvLetter_mem_alt {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Equiv.Perm (X × Bool)} (hτ : τ ∈ alternatingGroup (X × Bool)) :
    conjInvLetter τ ∈ alternatingGroup (X × Bool) := by
  rw [Equiv.Perm.mem_alternatingGroup] at hτ ⊢
  simp [conjInvLetter, map_mul, hτ]

/-- Forward rewrite map for `permPairComplex τ` on `(X, Bool)`. -/
def permPairPhiFun {X : Type*} (τ : Equiv.Perm (X × Bool)) :
    (X × Bool) × (Bool × Bool) → (Bool × Bool) × (X × Bool)
  | (a, (true, true)) => ((false, true), τ a)
  | (a, (false, true)) => ((true, true), conjInvLetter τ a)
  | (a, (true, false)) => ((false, false), τ⁻¹ a)
  | (a, (false, false)) => ((true, false), conjInvLetter τ⁻¹ a)

/-- Inverse rewrite map for `permPairPhiFun τ`. -/
def permPairPhiInv {X : Type*} (τ : Equiv.Perm (X × Bool)) :
    (Bool × Bool) × (X × Bool) → (X × Bool) × (Bool × Bool)
  | ((false, true), a) => (τ⁻¹ a, (true, true))
  | ((true, true), a) => (conjInvLetter τ⁻¹ a, (false, true))
  | ((false, false), a) => (τ a, (true, false))
  | ((true, false), a) => (conjInvLetter τ a, (false, false))

/-- Permutation-pair BMW square complex on `(X, Bool)` realizing `τ` on `X × Bool` while inducing
the fixed even double-transposition `(b, s) ↦ (!b, s)` on `Bool × Bool`. -/
def permPairComplex {X : Type*} (τ : Equiv.Perm (X × Bool)) : BMWSquareComplex X Bool where
  phi :=
    { toFun := permPairPhiFun τ
      invFun := permPairPhiInv τ
      left_inv := fun ⟨a, ⟨b, s⟩⟩ ↦ by
        cases b <;> cases s <;> simp [permPairPhiFun, permPairPhiInv, conjInvLetter_apply]
      right_inv := fun ⟨⟨b, s⟩, a⟩ ↦ by
        cases b <;> cases s <;> simp [permPairPhiFun, permPairPhiInv, conjInvLetter_apply] }
  inv_left a b := by
    rcases b with ⟨c, s⟩
    cases c <;> cases s <;> simp [permPairPhiFun, conjInvLetter_apply]
  inv_right a b := by
    rcases b with ⟨c, s⟩
    cases c <;> cases s <;> simp [permPairPhiFun, conjInvLetter_apply]

lemma permPairComplex_stepPermA_false_true {X : Type*} (τ : Equiv.Perm (X × Bool)) :
    (permPairComplex τ).stepPermA (false, true) = τ⁻¹ := by
  apply Equiv.ext; intro a; rfl

lemma permPairComplex_stepPermA_mem_alt {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Equiv.Perm (X × Bool)} (hτ : τ ∈ alternatingGroup (X × Bool)) (b : Bool × Bool) :
    (permPairComplex τ).stepPermA b ∈ alternatingGroup (X × Bool) := by
  rcases b with ⟨c, s⟩
  cases c <;> cases s
  · exact hτ
  · exact inv_mem hτ
  · exact conjInvLetter_mem_alt hτ
  · exact conjInvLetter_mem_alt (inv_mem hτ)

lemma permPairComplex_symm_stepPermA {X : Type*} (τ : Equiv.Perm (X × Bool)) (a : X × Bool)
    (b : Bool × Bool) :
    (permPairComplex τ).symm.stepPermA a b = (!b.1, b.2) := by
  rcases b with ⟨c, s⟩
  cases c <;> cases s <;> rfl

end PermPair

/-! ### 3. Three-by-Three Overlap-Free Alternating Grid Complex (`altGridComplex`) -/

section AltGrid

/-- Index type for each auxiliary border block in the 3×3 alternating grid. -/
abbrev GridIdx := Fin 3 × Bool

lemma card_gridIdx : Fintype.card GridIdx = 6 := by
  simp [GridIdx]

/-- Horizontal generator alphabet of the 3×3 alternating grid over `A₁`. -/
abbrev GridA (A₁ : Type*) := A₁ ⊕ GridIdx ⊕ GridIdx

lemma card_gridA (A₁ : Type*) [Fintype A₁] :
    Fintype.card (GridA A₁) = Fintype.card A₁ + 12 := by
  simp [GridA]

/-- Vertical generator alphabet of the 3×3 alternating grid over `B₁`. -/
abbrev GridB (B₁ : Type*) := B₁ ⊕ GridIdx ⊕ GridIdx

lemma card_gridB (B₁ : Type*) [Fintype B₁] :
    Fintype.card (GridB B₁) = Fintype.card B₁ + 12 := by
  simp [GridB]

/-- Embedding `(X ⊕ GridIdx) × Bool → GridA X × Bool` into blocks 1 and 2. -/
def embed12 {X : Type*} : (X ⊕ GridIdx) × Bool → GridA X × Bool
  | (Sum.inl x, s) => (Sum.inl x, s)
  | (Sum.inr i, s) => (Sum.inr (Sum.inl i), s)

/-- Embedding `(X ⊕ GridIdx) × Bool → GridA X × Bool` into blocks 1 and 3. -/
def embed13 {X : Type*} : (X ⊕ GridIdx) × Bool → GridA X × Bool
  | (Sum.inl x, s) => (Sum.inl x, s)
  | (Sum.inr i, s) => (Sum.inr (Sum.inr i), s)

lemma embed12_invLetter {X : Type*} (x : (X ⊕ GridIdx) × Bool) :
    embed12 (invLetter x) = invLetter (embed12 x) := by
  rcases x with ⟨a | i, s⟩ <;> rfl

lemma embed13_invLetter {X : Type*} (x : (X ⊕ GridIdx) × Bool) :
    embed13 (invLetter x) = invLetter (embed13 x) := by
  rcases x with ⟨a | i, s⟩ <;> rfl

/-- Fixed even involution `((j, c), s) ↦ ((j, !c), s)` on `GridIdx × Bool`. -/
def idxFlipPerm : Equiv.Perm (GridIdx × Bool) where
  toFun p := ((p.1.1, !p.1.2), p.2)
  invFun p := ((p.1.1, !p.1.2), p.2)
  left_inv := fun ⟨⟨_, c⟩, _⟩ ↦ by cases c <;> rfl
  right_inv := fun ⟨⟨_, c⟩, _⟩ ↦ by cases c <;> rfl

lemma idxFlipPerm_sign : Equiv.Perm.sign idxFlipPerm = 1 := by
  let flip : Equiv.Perm GridIdx :=
    { toFun := fun p ↦ (p.1, !p.2)
      invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, c⟩ ↦ by cases c <;> rfl
      right_inv := fun ⟨_, c⟩ ↦ by cases c <;> rfl }
  let e : GridIdx × Bool ≃ GridIdx ⊕ GridIdx :=
    { toFun := fun p ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1
      invFun := fun x ↦ x.elim (fun i ↦ (i, false)) (fun i ↦ (i, true))
      left_inv := fun ⟨_, s⟩ ↦ by cases s <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  have hconj : e.permCongr idxFlipPerm = Equiv.Perm.sumCongr flip flip := by
    apply Equiv.ext
    intro x
    cases x <;> rfl
  rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr]
  rcases Int.units_eq_one_or (Equiv.Perm.sign flip) with h | h <;> simp [h]

lemma idxFlipPerm_mem_alt : idxFlipPerm ∈ alternatingGroup (GridIdx × Bool) :=
  (Equiv.Perm.mem_alternatingGroup).mpr idxFlipPerm_sign

/-- Equivalence splitting `GridA X × Bool` into its 3 summands. -/
def gridSplit123 (X : Type*) :
    GridA X × Bool ≃ (X × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool) where
  toFun
    | (Sum.inl x, s) => Sum.inl (x, s)
    | (Sum.inr (Sum.inl i), s) => Sum.inr (Sum.inl (i, s))
    | (Sum.inr (Sum.inr i), s) => Sum.inr (Sum.inr (i, s))
  invFun
    | Sum.inl (x, s) => (Sum.inl x, s)
    | Sum.inr (Sum.inl (i, s)) => (Sum.inr (Sum.inl i), s)
    | Sum.inr (Sum.inr (i, s)) => (Sum.inr (Sum.inr i), s)
  left_inv := fun ⟨x, _⟩ ↦ by rcases x with _ | _ | _ <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Equivalence splitting `GridA X × Bool` into blocks `(1 ⊕ 3)` and block `2`. -/
def gridSplit13 (X : Type*) :
    GridA X × Bool ≃ ((X ⊕ GridIdx) × Bool) ⊕ (GridIdx × Bool) where
  toFun
    | (Sum.inl x, s) => Sum.inl (Sum.inl x, s)
    | (Sum.inr (Sum.inl i), s) => Sum.inr (i, s)
    | (Sum.inr (Sum.inr i), s) => Sum.inl (Sum.inr i, s)
  invFun
    | Sum.inl p => embed13 p
    | Sum.inr (i, s) => (Sum.inr (Sum.inl i), s)
  left_inv := fun ⟨x, _⟩ ↦ by rcases x with _ | _ | _ <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_ | _, _⟩ | ⟨_, _⟩ <;> rfl

/-- Equivalence splitting `GridA X × Bool` into blocks `(1 ⊕ 2)` and block `3`. -/
def gridSplit12 (X : Type*) :
    GridA X × Bool ≃ ((X ⊕ GridIdx) × Bool) ⊕ (GridIdx × Bool) where
  toFun
    | (Sum.inl x, s) => Sum.inl (Sum.inl x, s)
    | (Sum.inr (Sum.inl i), s) => Sum.inl (Sum.inr i, s)
    | (Sum.inr (Sum.inr i), s) => Sum.inr (i, s)
  invFun
    | Sum.inl p => embed12 p
    | Sum.inr (i, s) => (Sum.inr (Sum.inr i), s)
  left_inv := fun ⟨x, _⟩ ↦ by rcases x with _ | _ | _ <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_ | _, _⟩ | ⟨_, _⟩ <;> rfl

/-- Forward bijection for the 3×3 overlap-free alternating grid complex. -/
def altGridPhiFun {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool)) :
    (GridA A₁ × Bool) × (GridB B₁ × Bool) → (GridB B₁ × Bool) × (GridA A₁ × Bool)
  | ((Sum.inl a₁, sa), (Sum.inl b₁, sb)) =>
      let p := D₁.phi ((a₁, sa), (b₁, sb))
      ((Sum.inl p.1.1, p.1.2), (Sum.inl p.2.1, p.2.2))
  | ((Sum.inl a₁, sa), (Sum.inr (Sum.inl (k, d)), sb)) =>
      let p := (permPairComplex (τ k)).phi ((Sum.inl a₁, sa), (d, sb))
      ((Sum.inr (Sum.inl (k, p.1.1)), p.1.2), embed13 p.2)
  | ((Sum.inr (Sum.inr i), sa), (Sum.inr (Sum.inl (k, d)), sb)) =>
      let p := (permPairComplex (τ k)).phi ((Sum.inr i, sa), (d, sb))
      ((Sum.inr (Sum.inl (k, p.1.1)), p.1.2), embed13 p.2)
  | ((Sum.inl a₁, sa), (Sum.inr (Sum.inr (k, d)), sb)) =>
      let p := (permPairComplex (σ k)).phi ((Sum.inl a₁, sa), (d, sb))
      ((Sum.inr (Sum.inr (k, p.1.1)), p.1.2), embed12 p.2)
  | ((Sum.inr (Sum.inl i), sa), (Sum.inr (Sum.inr (k, d)), sb)) =>
      let p := (permPairComplex (σ k)).phi ((Sum.inr i, sa), (d, sb))
      ((Sum.inr (Sum.inr (k, p.1.1)), p.1.2), embed12 p.2)
  | ((Sum.inr (Sum.inl (j, c)), sa), (Sum.inl b₁, sb)) =>
      let p := (permPairComplex (α j)).phi.symm ((c, sa), (Sum.inl b₁, sb))
      (embed12 p.1, (Sum.inr (Sum.inl (j, p.2.1)), p.2.2))
  | ((Sum.inr (Sum.inl (j, c)), sa), (Sum.inr (Sum.inl i), sb)) =>
      let p := (permPairComplex (α j)).phi.symm ((c, sa), (Sum.inr i, sb))
      (embed12 p.1, (Sum.inr (Sum.inl (j, p.2.1)), p.2.2))
  | ((Sum.inr (Sum.inr (j, c)), sa), (Sum.inl b₁, sb)) =>
      let p := (permPairComplex (β j)).phi.symm ((c, sa), (Sum.inl b₁, sb))
      (embed13 p.1, (Sum.inr (Sum.inr (j, p.2.1)), p.2.2))
  | ((Sum.inr (Sum.inr (j, c)), sa), (Sum.inr (Sum.inr i), sb)) =>
      let p := (permPairComplex (β j)).phi.symm ((c, sa), (Sum.inr i, sb))
      (embed13 p.1, (Sum.inr (Sum.inr (j, p.2.1)), p.2.2))

/-- Inverse bijection for `altGridPhiFun`. -/
def altGridPhiInv {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool)) :
    (GridB B₁ × Bool) × (GridA A₁ × Bool) → (GridA A₁ × Bool) × (GridB B₁ × Bool)
  | ((Sum.inl b₁, sb), (Sum.inl a₁, sa)) =>
      let p := D₁.phi.symm ((b₁, sb), (a₁, sa))
      ((Sum.inl p.1.1, p.1.2), (Sum.inl p.2.1, p.2.2))
  | ((Sum.inr (Sum.inl (k, d)), sb), (Sum.inl a₁, sa)) =>
      let p := (permPairComplex (τ k)).phi.symm ((d, sb), (Sum.inl a₁, sa))
      (embed13 p.1, (Sum.inr (Sum.inl (k, p.2.1)), p.2.2))
  | ((Sum.inr (Sum.inl (k, d)), sb), (Sum.inr (Sum.inr i), sa)) =>
      let p := (permPairComplex (τ k)).phi.symm ((d, sb), (Sum.inr i, sa))
      (embed13 p.1, (Sum.inr (Sum.inl (k, p.2.1)), p.2.2))
  | ((Sum.inr (Sum.inr (k, d)), sb), (Sum.inl a₁, sa)) =>
      let p := (permPairComplex (σ k)).phi.symm ((d, sb), (Sum.inl a₁, sa))
      (embed12 p.1, (Sum.inr (Sum.inr (k, p.2.1)), p.2.2))
  | ((Sum.inr (Sum.inr (k, d)), sb), (Sum.inr (Sum.inl i), sa)) =>
      let p := (permPairComplex (σ k)).phi.symm ((d, sb), (Sum.inr i, sa))
      (embed12 p.1, (Sum.inr (Sum.inr (k, p.2.1)), p.2.2))
  | ((Sum.inl b₁, sb), (Sum.inr (Sum.inl (j, c)), sa)) =>
      let p := (permPairComplex (α j)).phi ((Sum.inl b₁, sb), (c, sa))
      ((Sum.inr (Sum.inl (j, p.1.1)), p.1.2), embed12 p.2)
  | ((Sum.inr (Sum.inl i), sb), (Sum.inr (Sum.inl (j, c)), sa)) =>
      let p := (permPairComplex (α j)).phi ((Sum.inr i, sb), (c, sa))
      ((Sum.inr (Sum.inl (j, p.1.1)), p.1.2), embed12 p.2)
  | ((Sum.inl b₁, sb), (Sum.inr (Sum.inr (j, c)), sa)) =>
      let p := (permPairComplex (β j)).phi ((Sum.inl b₁, sb), (c, sa))
      ((Sum.inr (Sum.inr (j, p.1.1)), p.1.2), embed13 p.2)
  | ((Sum.inr (Sum.inr i), sb), (Sum.inr (Sum.inr (j, c)), sa)) =>
      let p := (permPairComplex (β j)).phi ((Sum.inr i, sb), (c, sa))
      ((Sum.inr (Sum.inr (j, p.1.1)), p.1.2), embed13 p.2)

lemma altGridPhiFun_reg2 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (x : (A₁ ⊕ GridIdx) × Bool) (k : Fin 3) (d sb : Bool) :
    altGridPhiFun D₁ τ σ α β (embed13 x, (Sum.inr (Sum.inl (k, d)), sb)) =
      let p := (permPairComplex (τ k)).phi (x, (d, sb))
      ((Sum.inr (Sum.inl (k, p.1.1)), p.1.2), embed13 p.2) := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiInv_reg2 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (k : Fin 3) (d sb : Bool) (x : (A₁ ⊕ GridIdx) × Bool) :
    altGridPhiInv D₁ τ σ α β ((Sum.inr (Sum.inl (k, d)), sb), embed13 x) =
      let p := (permPairComplex (τ k)).phi.symm ((d, sb), x)
      (embed13 p.1, (Sum.inr (Sum.inl (k, p.2.1)), p.2.2)) := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiFun_reg3 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (x : (A₁ ⊕ GridIdx) × Bool) (k : Fin 3) (d sb : Bool) :
    altGridPhiFun D₁ τ σ α β (embed12 x, (Sum.inr (Sum.inr (k, d)), sb)) =
      let p := (permPairComplex (σ k)).phi (x, (d, sb))
      ((Sum.inr (Sum.inr (k, p.1.1)), p.1.2), embed12 p.2) := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiInv_reg3 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (k : Fin 3) (d sb : Bool) (x : (A₁ ⊕ GridIdx) × Bool) :
    altGridPhiInv D₁ τ σ α β ((Sum.inr (Sum.inr (k, d)), sb), embed12 x) =
      let p := (permPairComplex (σ k)).phi.symm ((d, sb), x)
      (embed12 p.1, (Sum.inr (Sum.inr (k, p.2.1)), p.2.2)) := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiFun_reg4 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (j : Fin 3) (c sa : Bool) (y : (B₁ ⊕ GridIdx) × Bool) :
    altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), sa), embed12 y) =
      let p := (permPairComplex (α j)).phi.symm ((c, sa), y)
      (embed12 p.1, (Sum.inr (Sum.inl (j, p.2.1)), p.2.2)) := by
  rcases y with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiInv_reg4 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (y : (B₁ ⊕ GridIdx) × Bool) (j : Fin 3) (c sa : Bool) :
    altGridPhiInv D₁ τ σ α β (embed12 y, (Sum.inr (Sum.inl (j, c)), sa)) =
      let p := (permPairComplex (α j)).phi (y, (c, sa))
      ((Sum.inr (Sum.inl (j, p.1.1)), p.1.2), embed12 p.2) := by
  rcases y with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiFun_reg5 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (j : Fin 3) (c sa : Bool) (y : (B₁ ⊕ GridIdx) × Bool) :
    altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), sa), embed13 y) =
      let p := (permPairComplex (β j)).phi.symm ((c, sa), y)
      (embed13 p.1, (Sum.inr (Sum.inr (j, p.2.1)), p.2.2)) := by
  rcases y with ⟨_ | _, _⟩ <;> rfl

lemma altGridPhiInv_reg5 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (y : (B₁ ⊕ GridIdx) × Bool) (j : Fin 3) (c sa : Bool) :
    altGridPhiInv D₁ τ σ α β (embed13 y, (Sum.inr (Sum.inr (j, c)), sa)) =
      let p := (permPairComplex (β j)).phi (y, (c, sa))
      ((Sum.inr (Sum.inr (j, p.1.1)), p.1.2), embed13 p.2) := by
  rcases y with ⟨_ | _, _⟩ <;> rfl

/-- Parameterized 3×3 overlap-free BMW square complex assembling `D₁` with four permutation-pair
border strips. -/
def altGridComplexOf {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool)) :
    BMWSquareComplex (GridA A₁) (GridB B₁) where
  phi :=
    { toFun := altGridPhiFun D₁ τ σ α β
      invFun := altGridPhiInv D₁ τ σ α β
      left_inv := fun ⟨⟨a, sa⟩, ⟨b, sb⟩⟩ ↦ by
        rcases a with a₁ | ⟨j, c⟩ | ⟨j, c⟩ <;> rcases b with b₁ | ⟨k, d⟩ | ⟨k, d⟩
        · simp [altGridPhiFun, altGridPhiInv, D₁.phi.symm_apply_apply]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β (embed13 (Sum.inl a₁, sa), (Sum.inr (Sum.inl (k, d)), sb)))
            = _
          rw [altGridPhiFun_reg2, altGridPhiInv_reg2]; simp [embed13]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β (embed12 (Sum.inl a₁, sa), (Sum.inr (Sum.inr (k, d)), sb)))
            = _
          rw [altGridPhiFun_reg3, altGridPhiInv_reg3]; simp [embed12]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), sa), embed12 (Sum.inl b₁, sb)))
            = _
          rw [altGridPhiFun_reg4, altGridPhiInv_reg4]; simp [embed12]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β
              ((Sum.inr (Sum.inl (j, c)), sa), embed12 (Sum.inr (k, d), sb))) = _
          rw [altGridPhiFun_reg4, altGridPhiInv_reg4]; simp [embed12]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β
              (embed12 (Sum.inr (j, c), sa), (Sum.inr (Sum.inr (k, d)), sb))) = _
          rw [altGridPhiFun_reg3, altGridPhiInv_reg3]; simp [embed12]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), sa), embed13 (Sum.inl b₁, sb)))
            = _
          rw [altGridPhiFun_reg5, altGridPhiInv_reg5]; simp [embed13]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β
              (embed13 (Sum.inr (j, c), sa), (Sum.inr (Sum.inl (k, d)), sb))) = _
          rw [altGridPhiFun_reg2, altGridPhiInv_reg2]; simp [embed13]
        · change altGridPhiInv D₁ τ σ α β
            (altGridPhiFun D₁ τ σ α β
              ((Sum.inr (Sum.inr (j, c)), sa), embed13 (Sum.inr (k, d), sb))) = _
          rw [altGridPhiFun_reg5, altGridPhiInv_reg5]; simp [embed13]
      right_inv := fun ⟨⟨b, sb⟩, ⟨a, sa⟩⟩ ↦ by
        rcases a with a₁ | ⟨j, c⟩ | ⟨j, c⟩ <;> rcases b with b₁ | ⟨k, d⟩ | ⟨k, d⟩
        · simp [altGridPhiFun, altGridPhiInv, D₁.phi.apply_symm_apply]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β ((Sum.inr (Sum.inl (k, d)), sb), embed13 (Sum.inl a₁, sa)))
            = _
          rw [altGridPhiInv_reg2, altGridPhiFun_reg2]; simp [embed13]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β ((Sum.inr (Sum.inr (k, d)), sb), embed12 (Sum.inl a₁, sa)))
            = _
          rw [altGridPhiInv_reg3, altGridPhiFun_reg3]; simp [embed12]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β (embed12 (Sum.inl b₁, sb), (Sum.inr (Sum.inl (j, c)), sa)))
            = _
          rw [altGridPhiInv_reg4, altGridPhiFun_reg4]; simp [embed12]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β
              (embed12 (Sum.inr (k, d), sb), (Sum.inr (Sum.inl (j, c)), sa))) = _
          rw [altGridPhiInv_reg4, altGridPhiFun_reg4]; simp [embed12]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β
              ((Sum.inr (Sum.inr (k, d)), sb), embed12 (Sum.inr (j, c), sa))) = _
          rw [altGridPhiInv_reg3, altGridPhiFun_reg3]; simp [embed12]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β (embed13 (Sum.inl b₁, sb), (Sum.inr (Sum.inr (j, c)), sa)))
            = _
          rw [altGridPhiInv_reg5, altGridPhiFun_reg5]; simp [embed13]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β
              ((Sum.inr (Sum.inl (k, d)), sb), embed13 (Sum.inr (j, c), sa))) = _
          rw [altGridPhiInv_reg2, altGridPhiFun_reg2]; simp [embed13]
        · change altGridPhiFun D₁ τ σ α β
            (altGridPhiInv D₁ τ σ α β
              (embed13 (Sum.inr (k, d), sb), (Sum.inr (Sum.inr (j, c)), sa))) = _
          rw [altGridPhiInv_reg5, altGridPhiFun_reg5]; simp [embed13] }
  inv_left a b := by
    have hreg2 : ∀ (x : (A₁ ⊕ GridIdx) × Bool) (k : Fin 3) (d sb : Bool),
        altGridPhiFun D₁ τ σ α β
          (invLetter (embed13 x),
            (altGridPhiFun D₁ τ σ α β (embed13 x, (Sum.inr (Sum.inl (k, d)), sb))).1) =
        ((Sum.inr (Sum.inl (k, d)), sb),
          invLetter (altGridPhiFun D₁ τ σ α β (embed13 x, (Sum.inr (Sum.inl (k, d)), sb))).2) := by
      intro x k d sb
      rw [← embed13_invLetter, altGridPhiFun_reg2, altGridPhiFun_reg2, ← embed13_invLetter]
      have h := (permPairComplex (τ k)).inv_left x (d, sb)
      simpa [Prod.mk.eta] using congrArg
        (fun p : (Bool × Bool) × ((A₁ ⊕ GridIdx) × Bool) ↦
          (((Sum.inr (Sum.inl (k, p.1.1)) : GridB B₁), p.1.2), embed13 p.2)) h
    have hreg3 : ∀ (x : (A₁ ⊕ GridIdx) × Bool) (k : Fin 3) (d sb : Bool),
        altGridPhiFun D₁ τ σ α β
          (invLetter (embed12 x),
            (altGridPhiFun D₁ τ σ α β (embed12 x, (Sum.inr (Sum.inr (k, d)), sb))).1) =
        ((Sum.inr (Sum.inr (k, d)), sb),
          invLetter (altGridPhiFun D₁ τ σ α β (embed12 x, (Sum.inr (Sum.inr (k, d)), sb))).2) := by
      intro x k d sb
      rw [← embed12_invLetter, altGridPhiFun_reg3, altGridPhiFun_reg3, ← embed12_invLetter]
      have h := (permPairComplex (σ k)).inv_left x (d, sb)
      simpa [Prod.mk.eta] using congrArg
        (fun p : (Bool × Bool) × ((A₁ ⊕ GridIdx) × Bool) ↦
          (((Sum.inr (Sum.inr (k, p.1.1)) : GridB B₁), p.1.2), embed12 p.2)) h
    have hreg4 : ∀ (j : Fin 3) (c sa : Bool) (y : (B₁ ⊕ GridIdx) × Bool),
        altGridPhiFun D₁ τ σ α β
          (invLetter (Sum.inr (Sum.inl (j, c)), sa),
            (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), sa), embed12 y)).1) =
        (embed12 y,
          invLetter (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), sa), embed12 y)).2) := by
      intro j c sa y
      rw [altGridPhiFun_reg4]
      change altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), !sa), embed12 _) = _
      rw [altGridPhiFun_reg4]
      have h := (permPairComplex (α j)).symm.inv_left (c, sa) y
      simpa [BMWSquareComplex.symm_phi, invLetter_mk, Prod.mk.eta] using congrArg
        (fun p : ((B₁ ⊕ GridIdx) × Bool) × (Bool × Bool) ↦
          (embed12 p.1, ((Sum.inr (Sum.inl (j, p.2.1)) : GridA A₁), p.2.2))) h
    have hreg5 : ∀ (j : Fin 3) (c sa : Bool) (y : (B₁ ⊕ GridIdx) × Bool),
        altGridPhiFun D₁ τ σ α β
          (invLetter (Sum.inr (Sum.inr (j, c)), sa),
            (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), sa), embed13 y)).1) =
        (embed13 y,
          invLetter (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), sa), embed13 y)).2) := by
      intro j c sa y
      rw [altGridPhiFun_reg5]
      change altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), !sa), embed13 _) = _
      rw [altGridPhiFun_reg5]
      have h := (permPairComplex (β j)).symm.inv_left (c, sa) y
      simpa [BMWSquareComplex.symm_phi, invLetter_mk, Prod.mk.eta] using congrArg
        (fun p : ((B₁ ⊕ GridIdx) × Bool) × (Bool × Bool) ↦
          (embed13 p.1, ((Sum.inr (Sum.inr (j, p.2.1)) : GridA A₁), p.2.2))) h
    rcases a with ⟨a₁ | ⟨j, c⟩ | ⟨j, c⟩, sa⟩ <;> rcases b with ⟨b₁ | ⟨k, d⟩ | ⟨k, d⟩, sb⟩
    · have h := D₁.inv_left (a₁, sa) (b₁, sb)
      simp only [invLetter_mk, altGridPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
      rw [show ((a₁, !sa), (D₁.phi ((a₁, sa), b₁, sb)).1) =
        (invLetter (a₁, sa), (D₁.phi ((a₁, sa), b₁, sb)).1) from rfl, h]
      rfl
    · exact hreg2 (Sum.inl a₁, sa) k d sb
    · exact hreg3 (Sum.inl a₁, sa) k d sb
    · exact hreg4 j c sa (Sum.inl b₁, sb)
    · exact hreg4 j c sa (Sum.inr (k, d), sb)
    · exact hreg3 (Sum.inr (j, c), sa) k d sb
    · exact hreg5 j c sa (Sum.inl b₁, sb)
    · exact hreg2 (Sum.inr (j, c), sa) k d sb
    · exact hreg5 j c sa (Sum.inr (k, d), sb)
  inv_right a b := by
    have hreg2 : ∀ (x : (A₁ ⊕ GridIdx) × Bool) (k : Fin 3) (d sb : Bool),
        altGridPhiFun D₁ τ σ α β
          ((altGridPhiFun D₁ τ σ α β (embed13 x, (Sum.inr (Sum.inl (k, d)), sb))).2,
            invLetter (Sum.inr (Sum.inl (k, d)), sb)) =
        (invLetter (altGridPhiFun D₁ τ σ α β (embed13 x, (Sum.inr (Sum.inl (k, d)), sb))).1,
          embed13 x) := by
      intro x k d sb
      rw [altGridPhiFun_reg2]
      change altGridPhiFun D₁ τ σ α β (embed13 _, (Sum.inr (Sum.inl (k, d)), !sb)) = _
      rw [altGridPhiFun_reg2]
      have h := (permPairComplex (τ k)).inv_right x (d, sb)
      simpa [invLetter_mk, Prod.mk.eta] using congrArg
        (fun p : (Bool × Bool) × ((A₁ ⊕ GridIdx) × Bool) ↦
          (((Sum.inr (Sum.inl (k, p.1.1)) : GridB B₁), p.1.2), embed13 p.2)) h
    have hreg3 : ∀ (x : (A₁ ⊕ GridIdx) × Bool) (k : Fin 3) (d sb : Bool),
        altGridPhiFun D₁ τ σ α β
          ((altGridPhiFun D₁ τ σ α β (embed12 x, (Sum.inr (Sum.inr (k, d)), sb))).2,
            invLetter (Sum.inr (Sum.inr (k, d)), sb)) =
        (invLetter (altGridPhiFun D₁ τ σ α β (embed12 x, (Sum.inr (Sum.inr (k, d)), sb))).1,
          embed12 x) := by
      intro x k d sb
      rw [altGridPhiFun_reg3]
      change altGridPhiFun D₁ τ σ α β (embed12 _, (Sum.inr (Sum.inr (k, d)), !sb)) = _
      rw [altGridPhiFun_reg3]
      have h := (permPairComplex (σ k)).inv_right x (d, sb)
      simpa [invLetter_mk, Prod.mk.eta] using congrArg
        (fun p : (Bool × Bool) × ((A₁ ⊕ GridIdx) × Bool) ↦
          (((Sum.inr (Sum.inr (k, p.1.1)) : GridB B₁), p.1.2), embed12 p.2)) h
    have hreg4 : ∀ (j : Fin 3) (c sa : Bool) (y : (B₁ ⊕ GridIdx) × Bool),
        altGridPhiFun D₁ τ σ α β
          ((altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), sa), embed12 y)).2,
            invLetter (embed12 y)) =
        (invLetter (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inl (j, c)), sa), embed12 y)).1,
          (Sum.inr (Sum.inl (j, c)), sa)) := by
      intro j c sa y
      rw [← embed12_invLetter, altGridPhiFun_reg4, altGridPhiFun_reg4, ← embed12_invLetter]
      have h := (permPairComplex (α j)).symm.inv_right (c, sa) y
      simpa [BMWSquareComplex.symm_phi, invLetter_mk, Prod.mk.eta] using congrArg
        (fun p : ((B₁ ⊕ GridIdx) × Bool) × (Bool × Bool) ↦
          (embed12 p.1, ((Sum.inr (Sum.inl (j, p.2.1)) : GridA A₁), p.2.2))) h
    have hreg5 : ∀ (j : Fin 3) (c sa : Bool) (y : (B₁ ⊕ GridIdx) × Bool),
        altGridPhiFun D₁ τ σ α β
          ((altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), sa), embed13 y)).2,
            invLetter (embed13 y)) =
        (invLetter (altGridPhiFun D₁ τ σ α β ((Sum.inr (Sum.inr (j, c)), sa), embed13 y)).1,
          (Sum.inr (Sum.inr (j, c)), sa)) := by
      intro j c sa y
      rw [← embed13_invLetter, altGridPhiFun_reg5, altGridPhiFun_reg5, ← embed13_invLetter]
      have h := (permPairComplex (β j)).symm.inv_right (c, sa) y
      simpa [BMWSquareComplex.symm_phi, invLetter_mk, Prod.mk.eta] using congrArg
        (fun p : ((B₁ ⊕ GridIdx) × Bool) × (Bool × Bool) ↦
          (embed13 p.1, ((Sum.inr (Sum.inr (j, p.2.1)) : GridA A₁), p.2.2))) h
    rcases a with ⟨a₁ | ⟨j, c⟩ | ⟨j, c⟩, sa⟩ <;> rcases b with ⟨b₁ | ⟨k, d⟩ | ⟨k, d⟩, sb⟩
    · have h := D₁.inv_right (a₁, sa) (b₁, sb)
      simp only [invLetter_mk, altGridPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
      rw [show ((D₁.phi ((a₁, sa), b₁, sb)).2, (b₁, !sb)) =
        ((D₁.phi ((a₁, sa), b₁, sb)).2, invLetter (b₁, sb)) from rfl, h]
      rfl
    · exact hreg2 (Sum.inl a₁, sa) k d sb
    · exact hreg3 (Sum.inl a₁, sa) k d sb
    · exact hreg4 j c sa (Sum.inl b₁, sb)
    · exact hreg4 j c sa (Sum.inr (k, d), sb)
    · exact hreg3 (Sum.inr (j, c), sa) k d sb
    · exact hreg5 j c sa (Sum.inl b₁, sb)
    · exact hreg2 (Sum.inr (j, c), sa) k d sb
    · exact hreg5 j c sa (Sum.inr (k, d), sb)

lemma altGridComplexOf_phi_inl {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (a : A₁ × Bool) (b : B₁ × Bool) :
    (altGridComplexOf D₁ τ σ α β).phi ((Sum.inl a.1, a.2), (Sum.inl b.1, b.2)) =
      ((Sum.inl (D₁.phi (a, b)).1.1, (D₁.phi (a, b)).1.2),
       (Sum.inl (D₁.phi (a, b)).2.1, (D₁.phi (a, b)).2.2)) := rfl

lemma altGridComplexOf_stepPermA_col1 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (b₁ : B₁) (sb : Bool) :
    (gridSplit123 A₁).permCongr ((altGridComplexOf D₁ τ σ α β).stepPermA (Sum.inl b₁, sb)) =
      Equiv.Perm.sumCongr (D₁.stepPermA (b₁, sb))
        (Equiv.Perm.sumCongr idxFlipPerm idxFlipPerm) := by
  apply Equiv.ext
  rintro (⟨a₁, sa⟩ | ⟨⟨j, c⟩, sa⟩ | ⟨⟨j, c⟩, sa⟩)
  · rfl
  · change gridSplit123 A₁ ((altGridPhiInv D₁ τ σ α β
      ((Sum.inl b₁, sb), (Sum.inr (Sum.inl (j, c)), sa))).1) = _
    dsimp [altGridPhiInv, gridSplit123, idxFlipPerm]
    cases c <;> cases sa <;> rfl
  · change gridSplit123 A₁ ((altGridPhiInv D₁ τ σ α β
      ((Sum.inl b₁, sb), (Sum.inr (Sum.inr (j, c)), sa))).1) = _
    dsimp [altGridPhiInv, gridSplit123, idxFlipPerm]
    cases c <;> cases sa <;> rfl

lemma altGridComplexOf_stepPermA_col2 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (k : Fin 3) (d sb : Bool) :
    (gridSplit13 A₁).permCongr
      ((altGridComplexOf D₁ τ σ α β).stepPermA (Sum.inr (Sum.inl (k, d)), sb)) =
      Equiv.Perm.sumCongr ((permPairComplex (τ k)).stepPermA (d, sb)) idxFlipPerm := by
  apply Equiv.ext
  rintro (x | ⟨⟨j, c⟩, sa⟩)
  · change gridSplit13 A₁ ((altGridPhiInv D₁ τ σ α β
      ((Sum.inr (Sum.inl (k, d)), sb), embed13 x)).1) = _
    rw [altGridPhiInv_reg2]
    dsimp only
    exact (gridSplit13 A₁).apply_symm_apply (Sum.inl _)
  · change gridSplit13 A₁ ((altGridPhiInv D₁ τ σ α β
      ((Sum.inr (Sum.inl (k, d)), sb), (Sum.inr (Sum.inl (j, c)), sa))).1) = _
    dsimp [altGridPhiInv, gridSplit13, idxFlipPerm]
    cases c <;> cases sa <;> rfl

lemma altGridComplexOf_stepPermA_col3 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (k : Fin 3) (d sb : Bool) :
    (gridSplit12 A₁).permCongr
      ((altGridComplexOf D₁ τ σ α β).stepPermA (Sum.inr (Sum.inr (k, d)), sb)) =
      Equiv.Perm.sumCongr ((permPairComplex (σ k)).stepPermA (d, sb)) idxFlipPerm := by
  apply Equiv.ext
  rintro (x | ⟨⟨j, c⟩, sa⟩)
  · change gridSplit12 A₁ ((altGridPhiInv D₁ τ σ α β
      ((Sum.inr (Sum.inr (k, d)), sb), embed12 x)).1) = _
    rw [altGridPhiInv_reg3]
    dsimp only
    exact (gridSplit12 A₁).apply_symm_apply (Sum.inl _)
  · change gridSplit12 A₁ ((altGridPhiInv D₁ τ σ α β
      ((Sum.inr (Sum.inr (k, d)), sb), (Sum.inr (Sum.inr (j, c)), sa))).1) = _
    dsimp [altGridPhiInv, gridSplit12, idxFlipPerm]
    cases c <;> cases sa <;> rfl

lemma altGridComplexOf_symm_stepPermA_row1 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (a₁ : A₁) (sa : Bool) :
    (gridSplit123 B₁).permCongr
      ((altGridComplexOf D₁ τ σ α β).symm.stepPermA (Sum.inl a₁, sa)) =
      Equiv.Perm.sumCongr (D₁.symm.stepPermA (a₁, sa))
        (Equiv.Perm.sumCongr idxFlipPerm idxFlipPerm) := by
  apply Equiv.ext
  rintro (⟨b₁, sb⟩ | ⟨⟨k, d⟩, sb⟩ | ⟨⟨k, d⟩, sb⟩)
  · rfl
  · change gridSplit123 B₁ ((altGridPhiFun D₁ τ σ α β
      ((Sum.inl a₁, sa), (Sum.inr (Sum.inl (k, d)), sb))).1) = _
    dsimp [altGridPhiFun, gridSplit123, idxFlipPerm]
    cases d <;> cases sb <;> rfl
  · change gridSplit123 B₁ ((altGridPhiFun D₁ τ σ α β
      ((Sum.inl a₁, sa), (Sum.inr (Sum.inr (k, d)), sb))).1) = _
    dsimp [altGridPhiFun, gridSplit123, idxFlipPerm]
    cases d <;> cases sb <;> rfl

lemma altGridComplexOf_symm_stepPermA_row2 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (j : Fin 3) (c sa : Bool) :
    (gridSplit12 B₁).permCongr
      ((altGridComplexOf D₁ τ σ α β).symm.stepPermA (Sum.inr (Sum.inl (j, c)), sa)) =
      Equiv.Perm.sumCongr ((permPairComplex (α j)).stepPermA (c, sa)) idxFlipPerm := by
  apply Equiv.ext
  rintro (y | ⟨⟨k, d⟩, sb⟩)
  · change gridSplit12 B₁ ((altGridPhiFun D₁ τ σ α β
      ((Sum.inr (Sum.inl (j, c)), sa), embed12 y)).1) = _
    rw [altGridPhiFun_reg4]
    dsimp only
    exact (gridSplit12 B₁).apply_symm_apply (Sum.inl _)
  · change gridSplit12 B₁ ((altGridPhiFun D₁ τ σ α β
      ((Sum.inr (Sum.inl (j, c)), sa), (Sum.inr (Sum.inr (k, d)), sb))).1) = _
    dsimp [altGridPhiFun, gridSplit12, idxFlipPerm]
    cases d <;> cases sb <;> rfl

lemma altGridComplexOf_symm_stepPermA_row3 {A₁ B₁ : Type*} (D₁ : BMWSquareComplex A₁ B₁)
    (τ σ : Fin 3 → Equiv.Perm ((A₁ ⊕ GridIdx) × Bool))
    (α β : Fin 3 → Equiv.Perm ((B₁ ⊕ GridIdx) × Bool))
    (j : Fin 3) (c sa : Bool) :
    (gridSplit13 B₁).permCongr
      ((altGridComplexOf D₁ τ σ α β).symm.stepPermA (Sum.inr (Sum.inr (j, c)), sa)) =
      Equiv.Perm.sumCongr ((permPairComplex (β j)).stepPermA (c, sa)) idxFlipPerm := by
  apply Equiv.ext
  rintro (y | ⟨⟨k, d⟩, sb⟩)
  · change gridSplit13 B₁ ((altGridPhiFun D₁ τ σ α β
      ((Sum.inr (Sum.inr (j, c)), sa), embed13 y)).1) = _
    rw [altGridPhiFun_reg5]
    dsimp only
    exact (gridSplit13 B₁).apply_symm_apply (Sum.inl _)
  · change gridSplit13 B₁ ((altGridPhiFun D₁ τ σ α β
      ((Sum.inr (Sum.inr (j, c)), sa), (Sum.inr (Sum.inl (k, d)), sb))).1) = _
    dsimp [altGridPhiFun, gridSplit13, idxFlipPerm]
    cases d <;> cases sb <;> rfl

/-- Any permutation of `α ⊕ β` fixing every `Sum.inr b` splits as `sumCongr σ 1`. -/
lemma exists_sumCongr_one_of_fixes_inr {α β : Type*} (ρ : Equiv.Perm (α ⊕ β))
    (hfix : ∀ b : β, ρ (Sum.inr b) = Sum.inr b) :
    ∃ σ : Equiv.Perm α, ρ = Equiv.Perm.sumCongr σ 1 := by
  have hfix_inv : ∀ b : β, ρ.symm (Sum.inr b) = Sum.inr b := fun b ↦
    ρ.injective (by rw [ρ.apply_symm_apply, hfix])
  have hto : ∀ a : α, ∃ a' : α, ρ (Sum.inl a) = Sum.inl a' := by
    intro a
    cases h : ρ (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      have := ρ.injective (h.trans (hfix b).symm)
      cases this
  have hinv : ∀ a : α, ∃ a' : α, ρ.symm (Sum.inl a) = Sum.inl a' := by
    intro a
    cases h : ρ.symm (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      have := ρ.symm.injective (h.trans (hfix_inv b).symm)
      cases this
  let σ : Equiv.Perm α :=
    { toFun := fun a ↦ Classical.choose (hto a)
      invFun := fun a ↦ Classical.choose (hinv a)
      left_inv := fun a ↦ by
        have h1 := Classical.choose_spec (hto a)
        have h2 := Classical.choose_spec (hinv (Classical.choose (hto a)))
        exact Sum.inl.inj (h2.symm.trans (by rw [← h1, ρ.symm_apply_apply]))
      right_inv := fun a ↦ by
        have h1 := Classical.choose_spec (hinv a)
        have h2 := Classical.choose_spec (hto (Classical.choose (hinv a)))
        exact Sum.inl.inj (h2.symm.trans (by rw [← h1, ρ.apply_symm_apply])) }
  refine ⟨σ, Equiv.ext fun x ↦ ?_⟩
  cases x with
  | inl a => exact Classical.choose_spec (hto a)
  | inr b => exact hfix b

/-- Canonical alternating-local 3×3 grid extension of a finite complex `D₁` with
`2 ≤ |A₁|, |B₁|`. -/
noncomputable def altGridComplex {A₁ B₁ : Type*}
    [Fintype A₁] [Fintype B₁]
    (D₁ : BMWSquareComplex A₁ B₁) (hA₁ : 2 ≤ Fintype.card A₁) (hB₁ : 2 ≤ Fintype.card B₁) :
    BMWSquareComplex (GridA A₁) (GridB B₁) :=
  let gA := altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)
  let gB := altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)
  altGridComplexOf D₁ gA gA gB gB

lemma altGridComplex_stepPermA_mem_alt {A₁ B₁ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁]
    (D₁ : BMWSquareComplex A₁ B₁) (hA₁ : 2 ≤ Fintype.card A₁) (hB₁ : 2 ≤ Fintype.card B₁)
    (hevenA : ∀ b : B₁ × Bool, D₁.stepPermA b ∈ alternatingGroup (A₁ × Bool))
    (b : GridB B₁ × Bool) :
    (altGridComplex D₁ hA₁ hB₁).stepPermA b ∈ alternatingGroup (GridA A₁ × Bool) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases b with ⟨b₁ | ⟨k, d⟩ | ⟨k, d⟩, sb⟩
  · rw [← Equiv.Perm.sign_permCongr (gridSplit123 A₁), altGridComplex,
      altGridComplexOf_stepPermA_col1, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr,
      idxFlipPerm_sign, (Equiv.Perm.mem_alternatingGroup).mp (hevenA (b₁, sb))]
    simp
  · rw [← Equiv.Perm.sign_permCongr (gridSplit13 A₁), altGridComplex,
      altGridComplexOf_stepPermA_col2, Equiv.Perm.sign_sumCongr, idxFlipPerm_sign,
      (Equiv.Perm.mem_alternatingGroup).mp
        (permPairComplex_stepPermA_mem_alt (altGen_mem_alt _ k) (d, sb))]
    simp
  · rw [← Equiv.Perm.sign_permCongr (gridSplit12 A₁), altGridComplex,
      altGridComplexOf_stepPermA_col3, Equiv.Perm.sign_sumCongr, idxFlipPerm_sign,
      (Equiv.Perm.mem_alternatingGroup).mp
        (permPairComplex_stepPermA_mem_alt (altGen_mem_alt _ k) (d, sb))]
    simp

lemma altGridComplex_symm_stepPermA_mem_alt {A₁ B₁ : Type*}
    [Fintype A₁] [Fintype B₁] [DecidableEq B₁]
    (D₁ : BMWSquareComplex A₁ B₁) (hA₁ : 2 ≤ Fintype.card A₁) (hB₁ : 2 ≤ Fintype.card B₁)
    (hevenB : ∀ a : A₁ × Bool, D₁.symm.stepPermA a ∈ alternatingGroup (B₁ × Bool))
    (a : GridA A₁ × Bool) :
    (altGridComplex D₁ hA₁ hB₁).symm.stepPermA a ∈ alternatingGroup (GridB B₁ × Bool) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases a with ⟨a₁ | ⟨j, c⟩ | ⟨j, c⟩, sa⟩
  · rw [← Equiv.Perm.sign_permCongr (gridSplit123 B₁), altGridComplex,
      altGridComplexOf_symm_stepPermA_row1, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr,
      idxFlipPerm_sign, (Equiv.Perm.mem_alternatingGroup).mp (hevenB (a₁, sa))]
    simp
  · rw [← Equiv.Perm.sign_permCongr (gridSplit12 B₁), altGridComplex,
      altGridComplexOf_symm_stepPermA_row2, Equiv.Perm.sign_sumCongr, idxFlipPerm_sign,
      (Equiv.Perm.mem_alternatingGroup).mp
        (permPairComplex_stepPermA_mem_alt (altGen_mem_alt _ j) (c, sa))]
    simp
  · rw [← Equiv.Perm.sign_permCongr (gridSplit13 B₁), altGridComplex,
      altGridComplexOf_symm_stepPermA_row3, Equiv.Perm.sign_sumCongr, idxFlipPerm_sign,
      (Equiv.Perm.mem_alternatingGroup).mp
        (permPairComplex_stepPermA_mem_alt (altGen_mem_alt _ j) (c, sa))]
    simp

/-- Helper: every even element of `FreeGroup B` yields an `inr`-element of `evenSubgroup D` fixing
vertex `1` of `freeCayleyTree A`. -/
lemma inr_mem_evenSubgroup_of_parity {A B : Type*} (D : BMWSquareComplex A B)
    {v : FreeGroup B} (hv : freeGroupParity B v = 1) :
    BMWGroup.inr D v ∈ BMWGroup.evenSubgroup D := by
  change (freeGroupParity A (BMWGroup.pr₁ D (BMWGroup.inr D v) 1),
    freeGroupParity B (BMWGroup.pr₂ D (BMWGroup.inr D v) 1)) = (1, 1)
  rw [BMWGroup.pr₁_inr_one, BMWGroup.pr₂_inr, mul_one, map_one, hv]

/-- Helper: every even element of `FreeGroup A` yields an `inl`-element of `evenSubgroup D` fixing
vertex `1` of `freeCayleyTree B`. -/
lemma inl_mem_evenSubgroup_of_parity {A B : Type*} (D : BMWSquareComplex A B)
    {u : FreeGroup A} (hu : freeGroupParity A u = 1) :
    BMWGroup.inl D u ∈ BMWGroup.evenSubgroup D := by
  change (freeGroupParity A (BMWGroup.pr₁ D (BMWGroup.inl D u) 1),
    freeGroupParity B (BMWGroup.pr₂ D (BMWGroup.inl D u) 1)) = (1, 1)
  rw [BMWGroup.pr₁_inl, mul_one, BMWGroup.pr₂_inl_one, map_one, hu]

end AltGrid

end Group.BurgerMozes
