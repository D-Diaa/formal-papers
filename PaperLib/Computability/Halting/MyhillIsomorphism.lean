module

public import Mathlib.Computability.Reduce
import TauCeti.Computability.Primrec.List

/-!
# Myhill's Isomorphism Theorem

This module formalizes Myhill's Isomorphism Theorem (1955) constructively: two predicates (or
subsets) on denumerable types are one-one equivalent (`OneOneEquiv`) if and only if there exists a
computable bijection (`Equiv.Computable`) transporting one to the other.

Given injective maps `f g : ℕ → ℕ`, we construct an explicit, `Classical.choice`-free, primitive
recursive permutation `Equiv.myhillNat hf hg : ℕ ≃ ℕ` via a fuel-bounded zig-zag table:
- `Equiv.myhillChase` chases images along a finite partial correspondence `L : List (ℕ × ℕ)`; when
  `(L.map Prod.fst).Nodup` and `x ∉ L.map Prod.fst`, `L.length` steps reach an element outside
  `L.map Prod.snd` by constructive list pigeonhole and injectivity of `f`.
- `Equiv.myhillFwdStep` and `Equiv.myhillBwdStep` extend `L` on the left and right, with
  `Equiv.myhillBwdStep` defined symmetrically via `Prod.swap`.
- `Equiv.myhillTable` alternates forward and backward steps so stage `n + 1` covers `n` in both
  coordinates while preserving `List.Nodup` and predicate equivalence.
- `Equiv.myhillNat` looks up partners at stages `x + 1` and `y + 1`, is primitive recursive when
  `f, g` are primitive recursive (`Equiv.primrec_myhillNat`), computable when `f, g` are computable
  (`Equiv.computable_myhillNat`), and transports intertwined predicates (`Equiv.myhillNat_iff`).
- Lifting across `Denumerable.eqv` yields `OneOneEquiv.exists_computable_equiv`,
  `oneOneEquiv_iff_exists_computable_equiv`, `oneOneEquiv_mem_iff_exists_computable_equiv`, and
  concrete positive and negative non-vacuity witnesses on `ℕ`.

## Main declarations

- `Equiv.myhillChase`, `Equiv.myhillFwdStep`, `Equiv.myhillBwdStep`, `Equiv.myhillTable`:
  fuel-bounded chase, forward/backward extension steps, and staged zig-zag correspondences on `ℕ`.
- `Equiv.myhillNat`: constructive bijection `ℕ ≃ ℕ` built from injective `f, g : ℕ → ℕ`.
- `Equiv.primrec_myhillNat`, `Equiv.computable_myhillNat`, `Equiv.myhillNat_iff`: primitive
  recursiveness, computability, and predicate transport for `Equiv.myhillNat`.
- `Equiv.exists_primrec_equiv_of_injective`: primitive recursive isomorphism theorem on
  `Denumerable` types.
- `OneOneEquiv.exists_computable_equiv`, `oneOneEquiv_iff_exists_computable_equiv`,
  `oneOneEquiv_mem_iff_exists_computable_equiv`: Myhill's Isomorphism Theorem for predicates and
  sets on `Denumerable` types.
- `oneOneEquiv_even_mulFour`, `exists_computable_equiv_even_mulFour`,
  `not_oneOneEquiv_empty_univ_nat`, `not_oneOneEquiv_singleton_pair_nat`: positive and negative
  non-vacuity witnesses on `ℕ`.
-/

public section

namespace Equiv

/-! ### Constructive List Pigeonhole and Back-and-Forth Chase on `ℕ` -/

private lemma length_erase_succ {a : ℕ} :
    ∀ {s : List ℕ}, a ∈ s → (s.erase a).length + 1 = s.length
  | b :: s, h => by
    rw [List.erase_cons]
    if hab : b == a then simp [hab] else
      have ha : a ∈ s := (List.mem_cons.mp h).resolve_left fun e ↦ hab (beq_iff_eq.mpr e.symm)
      simp [hab, length_erase_succ ha]

private lemma mem_erase_of_ne_mem {a b : ℕ} (hab : a ≠ b) :
    ∀ {s : List ℕ}, a ∈ s → a ∈ s.erase b
  | c :: s, h => by
    rw [List.erase_cons]
    if hcb : c == b then
      simpa [hcb] using (List.mem_cons.mp h).resolve_left fun e ↦ hab (e.trans (beq_iff_eq.mp hcb))
    else
      rcases List.mem_cons.mp h with rfl | hs
      · simp [hcb]
      · simp [hcb, mem_erase_of_ne_mem hab hs]

private lemma le_length_of_injOn_lt :
    ∀ {n : ℕ} {s : List ℕ} {y : ℕ → ℕ},
      (∀ i < n, y i ∈ s) → (∀ i < n, ∀ j < n, y i = y j → i = j) → n ≤ s.length
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, s, y, hmem, hinj =>
    have hmem' : ∀ i < n, y i ∈ s.erase (y n) := fun i hi ↦
      mem_erase_of_ne_mem
        (fun h ↦ Nat.ne_of_lt hi (hinj i (Nat.lt_succ_of_lt hi) n (Nat.lt_succ_self n) h))
        (hmem i (Nat.lt_succ_of_lt hi))
    length_erase_succ (hmem n (Nat.lt_succ_self n)) ▸ Nat.succ_le_succ
      (le_length_of_injOn_lt hmem' fun i hi j hj ↦
        hinj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))

/-- Fuel-bounded chase along `L : List (ℕ × ℕ)` under `f : ℕ → ℕ` starting from `y₀ : ℕ`: at each
step, if `L.find? (fun p ↦ p.2 == y)` is `some p`, advance `y ↦ f p.1`; otherwise halt at `y`. -/
def myhillChase (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (y₀ : ℕ) : ℕ → ℕ
  | 0 => y₀
  | k + 1 =>
    match L.find? (fun p ↦ p.2 == myhillChase f L y₀ k) with
    | some p => f p.1
    | none => myhillChase f L y₀ k

/-- Untagged iterate characterization of `Equiv.myhillChase`. -/
lemma myhillChase_def (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (y₀ k : ℕ) :
    myhillChase f L y₀ k =
      (fun y ↦ match L.find? (fun p ↦ p.2 == y) with | some p => f p.1 | none => y)^[k] y₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- At `0` fuel steps, `Equiv.myhillChase` returns `y₀`. -/
@[simp, grind =] theorem myhillChase_zero (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (y₀ : ℕ) :
    myhillChase f L y₀ 0 = y₀ := by rfl

/-- Successor fuel step of `Equiv.myhillChase`. -/
@[simp, grind =] theorem myhillChase_succ (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (y₀ k : ℕ) :
    myhillChase f L y₀ (k + 1) =
      match L.find? (fun p ↦ p.2 == myhillChase f L y₀ k) with
      | some p => f p.1
      | none => myhillChase f L y₀ k := by rfl

/-- Chasing along `[]` leaves `y₀` fixed for every fuel bound. -/
@[simp, grind =] theorem myhillChase_nil (f : ℕ → ℕ) (y₀ k : ℕ) :
    myhillChase f [] y₀ k = y₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

private lemma mem_and_eq_of_find?_fst {L : List (ℕ × ℕ)} {x : ℕ} {p : ℕ × ℕ}
    (h : L.find? (fun q ↦ q.1 == x) = some p) : p ∈ L ∧ p.1 = x :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (@List.find?_some _ (fun q ↦ q.1 == x) p L h)⟩

private lemma mem_and_eq_of_find?_snd {L : List (ℕ × ℕ)} {y : ℕ} {p : ℕ × ℕ}
    (h : L.find? (fun q ↦ q.2 == y) = some p) : p ∈ L ∧ p.2 = y :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (@List.find?_some _ (fun q ↦ q.2 == y) p L h)⟩

private lemma myhillChase_eq_of_notMem_map_snd {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {y₀ i j : ℕ}
    (hi : myhillChase f L y₀ i ∉ L.map Prod.snd) (hij : i ≤ j) :
    myhillChase f L y₀ j = myhillChase f L y₀ i := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; rfl
  | succ j ih =>
    rcases Nat.of_le_succ hij with hle | rfl
    · rw [myhillChase_succ, ih hle]
      cases hfind : L.find? (fun p ↦ p.2 == myhillChase f L y₀ i) with
      | none => rfl
      | some p =>
        obtain ⟨hp_mem, hp_eq⟩ := mem_and_eq_of_find?_snd hfind
        exact False.elim (hi (hp_eq ▸ List.mem_map_of_mem hp_mem))
    · rfl

private lemma exists_mem_of_myhillChase_mem_map_snd {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {y₀ k : ℕ}
    (hk : myhillChase f L y₀ k ∈ L.map Prod.snd) :
    ∃ p ∈ L, p.2 = myhillChase f L y₀ k ∧ myhillChase f L y₀ (k + 1) = f p.1 := by
  have hisSome : (L.find? (fun p ↦ p.2 == myhillChase f L y₀ k)).isSome = true := by
    rw [List.find?_isSome]
    rcases List.mem_map.mp hk with ⟨p, hpL, hp₂⟩
    exact ⟨p, hpL, beq_iff_eq.mpr hp₂⟩
  cases hfind : L.find? (fun p ↦ p.2 == myhillChase f L y₀ k) with
  | none => simp [hfind] at hisSome
  | some p =>
    obtain ⟨hp_mem, hp_eq⟩ := mem_and_eq_of_find?_snd hfind
    exact ⟨p, hp_mem, hp_eq, by simp [hfind]⟩

/-- If `f : ℕ → ℕ` is injective, `(L.map Prod.fst).Nodup`, and `x ∉ L.map Prod.fst`, then chasing
`f x` through `L` for `L.length` steps reaches an element outside `L.map Prod.snd`. -/
theorem myhillChase_notMem_map_snd {f : ℕ → ℕ} (hf : Function.Injective f) {L : List (ℕ × ℕ)}
    (hL₁ : (L.map Prod.fst).Nodup) {x : ℕ} (hx : x ∉ L.map Prod.fst) :
    myhillChase f L (f x) L.length ∉ L.map Prod.snd := by
  intro hfinal
  have hmem_all : ∀ i ≤ L.length, myhillChase f L (f x) i ∈ L.map Prod.snd := fun i hi ↦
    if hyi : myhillChase f L (f x) i ∈ L.map Prod.snd then hyi
    else False.elim (hyi (myhillChase_eq_of_notMem_map_snd hyi hi ▸ hfinal))
  have hno_cycle : ∀ i j, i < j → j ≤ L.length →
      myhillChase f L (f x) i ≠ myhillChase f L (f x) j := by
    intro i; induction i with
    | zero =>
      intro j hj₀ hjL heq
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₀)
      obtain ⟨pm, hpmL, _, hstep_m⟩ :=
        exists_mem_of_myhillChase_mem_map_snd (hmem_all m (Nat.le_of_succ_le hjL))
      rw [myhillChase_zero, hstep_m] at heq
      exact hx (hf heq ▸ List.mem_map_of_mem hpmL)
    | succ i ih =>
      intro j hji hjL heq
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hji))
      have him : i < m := Nat.lt_of_succ_lt_succ hji
      have hmL : m ≤ L.length := Nat.le_of_succ_le hjL
      obtain ⟨pi, hpiL, hpi₂, hstep_i⟩ :=
        exists_mem_of_myhillChase_mem_map_snd (hmem_all i (Nat.le_trans (Nat.le_of_lt him) hmL))
      obtain ⟨pm, hpmL, hpm₂, hstep_m⟩ := exists_mem_of_myhillChase_mem_map_snd (hmem_all m hmL)
      rw [hstep_i, hstep_m] at heq
      have hp_eq : pi = pm := List.inj_on_of_nodup_map hL₁ hpiL hpmL (hf heq)
      exact ih m him hmL (by rw [← hpi₂, ← hpm₂, hp_eq])
  have hinj : ∀ i < L.length + 1, ∀ j < L.length + 1,
      myhillChase f L (f x) i = myhillChase f L (f x) j → i = j := fun i hi j hj heq ↦ by
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · exact False.elim (hno_cycle i j hij (Nat.le_of_lt_succ hj) heq)
    · rfl
    · exact False.elim (hno_cycle j i hji (Nat.le_of_lt_succ hi) heq.symm)
  have hcard := le_length_of_injOn_lt (fun i hi ↦ hmem_all i (Nat.le_of_lt_succ hi)) hinj
  rw [List.length_map] at hcard
  exact Nat.not_succ_le_self L.length hcard

/-- If `f` transports `p` to `q` and every pair in `L` respects `(p, q)`, then every step of
`Equiv.myhillChase f L (f x)` preserves the truth value of `p x`. -/
theorem myhillChase_iff {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {p q : ℕ → Prop}
    (hpf : ∀ a, p a ↔ q (f a)) (hL : ∀ pair ∈ L, p pair.1 ↔ q pair.2) (x k : ℕ) :
    p x ↔ q (myhillChase f L (f x) k) := by
  induction k with
  | zero => exact hpf x
  | succ k ih =>
    rw [myhillChase_succ]
    cases hfind : L.find? (fun pair ↦ pair.2 == myhillChase f L (f x) k) with
    | none => exact ih
    | some pair =>
      obtain ⟨hp_mem, hp_eq⟩ := mem_and_eq_of_find?_snd hfind
      exact ih.trans (hp_eq ▸ (hL pair hp_mem).symm.trans (hpf pair.1))

private lemma map_fst_map_swap (L : List (ℕ × ℕ)) :
    (L.map Prod.swap).map Prod.fst = L.map Prod.snd := by rw [List.map_map]; rfl

private lemma map_snd_map_swap (L : List (ℕ × ℕ)) :
    (L.map Prod.swap).map Prod.snd = L.map Prod.fst := by rw [List.map_map]; rfl

private lemma map_swap_map_swap (L : List (ℕ × ℕ)) :
    (L.map Prod.swap).map Prod.swap = L := by simp [List.map_map]

/-- If `g : ℕ → ℕ` is injective, `(L.map Prod.snd).Nodup`, and `y ∉ L.map Prod.snd`, then chasing
`g y` through `L.map Prod.swap` for `L.length` steps reaches an element outside
`L.map Prod.fst`. -/
theorem myhillChase_swap_notMem_map_fst {g : ℕ → ℕ} (hg : Function.Injective g)
    {L : List (ℕ × ℕ)} (hL₂ : (L.map Prod.snd).Nodup) {y : ℕ} (hy : y ∉ L.map Prod.snd) :
    myhillChase g (L.map Prod.swap) (g y) L.length ∉ L.map Prod.fst := by
  have hL_swap : ((L.map Prod.swap).map Prod.fst).Nodup := by
    rw [map_fst_map_swap]; exact hL₂
  have hy_swap : y ∉ (L.map Prod.swap).map Prod.fst := by
    rw [map_fst_map_swap]; exact hy
  have h := myhillChase_notMem_map_snd hg hL_swap hy_swap
  rwa [List.length_map, map_snd_map_swap] at h

/-- If `g` transports `q` to `p` and every pair in `L` respects `(p, q)`, then every step of
`Equiv.myhillChase g (L.map Prod.swap) (g y)` preserves the truth value of `q y`. -/
theorem myhillChase_swap_iff {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {p q : ℕ → Prop}
    (hqg : ∀ b, q b ↔ p (g b)) (hL : ∀ pair ∈ L, p pair.1 ↔ q pair.2) (y k : ℕ) :
    q y ↔ p (myhillChase g (L.map Prod.swap) (g y) k) := by
  have hL_swap : ∀ pair ∈ L.map Prod.swap, q pair.1 ↔ p pair.2 := fun pair hpair ↦ by
    rcases List.mem_map.mp hpair with ⟨orig, horig, rfl⟩
    exact (hL orig horig).symm
  exact myhillChase_iff hqg hL_swap y k

/-! ### Forward and Backward Extension Steps -/

/-- Forward zig-zag step on `ℕ`: leaves `L` unchanged if `x ∈ L.map Prod.fst`, and otherwise
appends `(x, myhillChase f L (f x) L.length)`. -/
def myhillFwdStep (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  if x ∈ L.map Prod.fst then L else L ++ [(x, myhillChase f L (f x) L.length)]

/-- Untagged definitional unfolding of `Equiv.myhillFwdStep`. -/
lemma myhillFwdStep_def (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    myhillFwdStep f L x =
      if x ∈ L.map Prod.fst then L else L ++ [(x, myhillChase f L (f x) L.length)] := by rfl

/-- When `x ∈ L.map Prod.fst`, `Equiv.myhillFwdStep` leaves `L` unchanged. -/
@[simp, grind =] theorem myhillFwdStep_of_mem {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hx : x ∈ L.map Prod.fst) : myhillFwdStep f L x = L := by simp [myhillFwdStep_def, hx]

/-- When `x ∉ L.map Prod.fst`, `Equiv.myhillFwdStep` appends `(x, y_final)` to `L`. -/
@[simp, grind =] theorem myhillFwdStep_of_notMem {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hx : x ∉ L.map Prod.fst) :
    myhillFwdStep f L x = L ++ [(x, myhillChase f L (f x) L.length)] := by
  simp [myhillFwdStep_def, hx]

/-- `Equiv.myhillFwdStep` extends `L` as a list prefix. -/
theorem prefix_myhillFwdStep (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    L <+: myhillFwdStep f L x :=
  if hx : x ∈ L.map Prod.fst then by simp [hx] else by simp [hx]

/-- After `Equiv.myhillFwdStep f L x`, `x` belongs to `(myhillFwdStep f L x).map Prod.fst`. -/
theorem mem_map_fst_myhillFwdStep_self (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    x ∈ (myhillFwdStep f L x).map Prod.fst :=
  if hx : x ∈ L.map Prod.fst then by simp [hx] else by simp [hx]

/-- `Equiv.myhillFwdStep` preserves duplicate-freeness of first coordinates. -/
theorem nodup_map_fst_myhillFwdStep {f : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hL₁ : (L.map Prod.fst).Nodup) (x : ℕ) : ((myhillFwdStep f L x).map Prod.fst).Nodup :=
  if hx : x ∈ L.map Prod.fst then by simpa [hx] using hL₁ else by
    simp only [hx, not_false_eq_true, myhillFwdStep_of_notMem, List.map_append, List.map_cons,
      List.map_nil]
    exact List.nodup_append'.mpr ⟨hL₁, List.nodup_singleton x, List.disjoint_singleton.mpr hx⟩

/-- When `f` is injective and `L` has duplicate-free coordinates, `Equiv.myhillFwdStep` preserves
duplicate-freeness of second coordinates. -/
theorem nodup_map_snd_myhillFwdStep {f : ℕ → ℕ} (hf : Function.Injective f) {L : List (ℕ × ℕ)}
    (hL₁ : (L.map Prod.fst).Nodup) (hL₂ : (L.map Prod.snd).Nodup) (x : ℕ) :
    ((myhillFwdStep f L x).map Prod.snd).Nodup :=
  if hx : x ∈ L.map Prod.fst then by simpa [hx] using hL₂ else by
    have hy := myhillChase_notMem_map_snd hf hL₁ hx
    simp only [hx, not_false_eq_true, myhillFwdStep_of_notMem, List.map_append, List.map_cons,
      List.map_nil]
    exact List.nodup_append'.mpr ⟨hL₂, List.nodup_singleton _, List.disjoint_singleton.mpr hy⟩

/-- `Equiv.myhillFwdStep` preserves pairwise membership equivalence `(p pair.1 ↔ q pair.2)`. -/
theorem forall_mem_myhillFwdStep_iff {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {p q : ℕ → Prop}
    (hpf : ∀ a, p a ↔ q (f a)) (hL : ∀ pair ∈ L, p pair.1 ↔ q pair.2) (x : ℕ) :
    ∀ pair ∈ myhillFwdStep f L x, p pair.1 ↔ q pair.2 :=
  if hx : x ∈ L.map Prod.fst then by simpa [hx] using hL else fun pair hpair ↦ by
    simp only [hx, not_false_eq_true, myhillFwdStep_of_notMem, List.mem_append,
      List.mem_singleton] at hpair
    rcases hpair with hpair | rfl
    · exact hL pair hpair
    · exact myhillChase_iff hpf hL x L.length

/-- Backward zig-zag step on `ℕ`, defined symmetrically via `Prod.swap` and `myhillFwdStep`. -/
def myhillBwdStep (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) : List (ℕ × ℕ) :=
  (myhillFwdStep g (L.map Prod.swap) y).map Prod.swap

/-- Untagged definitional unfolding of `Equiv.myhillBwdStep`. -/
lemma myhillBwdStep_def (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) :
    myhillBwdStep g L y = (myhillFwdStep g (L.map Prod.swap) y).map Prod.swap := by rfl

/-- When `y ∈ L.map Prod.snd`, `Equiv.myhillBwdStep` leaves `L` unchanged. -/
@[simp, grind =] theorem myhillBwdStep_of_mem {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {y : ℕ}
    (hy : y ∈ L.map Prod.snd) : myhillBwdStep g L y = L := by
  rw [myhillBwdStep_def, myhillFwdStep_of_mem ((map_fst_map_swap L).symm ▸ hy), map_swap_map_swap]

/-- When `y ∉ L.map Prod.snd`, `Equiv.myhillBwdStep` appends `(x_final, y)` to `L`. -/
@[simp, grind =] theorem myhillBwdStep_of_notMem {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {y : ℕ}
    (hy : y ∉ L.map Prod.snd) :
    myhillBwdStep g L y = L ++ [(myhillChase g (L.map Prod.swap) (g y) L.length, y)] := by
  rw [myhillBwdStep_def, myhillFwdStep_of_notMem ((map_fst_map_swap L).symm ▸ hy), List.map_append,
    map_swap_map_swap, List.length_map]; rfl

/-- `Equiv.myhillBwdStep` extends `L` as a list prefix. -/
theorem prefix_myhillBwdStep (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) :
    L <+: myhillBwdStep g L y := by
  simpa [myhillBwdStep_def, map_swap_map_swap] using
    (prefix_myhillFwdStep g (L.map Prod.swap) y).map Prod.swap

/-- After `Equiv.myhillBwdStep g L y`, `y` belongs to `(myhillBwdStep g L y).map Prod.snd`. -/
theorem mem_map_snd_myhillBwdStep_self (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) :
    y ∈ (myhillBwdStep g L y).map Prod.snd := by
  rw [myhillBwdStep_def, map_snd_map_swap]
  exact mem_map_fst_myhillFwdStep_self g (L.map Prod.swap) y

/-- `Equiv.myhillBwdStep` preserves duplicate-freeness of second coordinates. -/
theorem nodup_map_snd_myhillBwdStep {g : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hL₂ : (L.map Prod.snd).Nodup) (y : ℕ) : ((myhillBwdStep g L y).map Prod.snd).Nodup := by
  rw [myhillBwdStep_def, map_snd_map_swap]
  exact nodup_map_fst_myhillFwdStep ((map_fst_map_swap L).symm ▸ hL₂) y

/-- When `g` is injective and `L` has duplicate-free coordinates, `Equiv.myhillBwdStep` preserves
duplicate-freeness of first coordinates. -/
theorem nodup_map_fst_myhillBwdStep {g : ℕ → ℕ} (hg : Function.Injective g) {L : List (ℕ × ℕ)}
    (hL₁ : (L.map Prod.fst).Nodup) (hL₂ : (L.map Prod.snd).Nodup) (y : ℕ) :
    ((myhillBwdStep g L y).map Prod.fst).Nodup := by
  rw [myhillBwdStep_def, map_fst_map_swap]
  exact nodup_map_snd_myhillFwdStep hg ((map_fst_map_swap L).symm ▸ hL₂)
    ((map_snd_map_swap L).symm ▸ hL₁) y

/-- `Equiv.myhillBwdStep` preserves pairwise membership equivalence `(p pair.1 ↔ q pair.2)`. -/
theorem forall_mem_myhillBwdStep_iff {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {p q : ℕ → Prop}
    (hqg : ∀ b, q b ↔ p (g b)) (hL : ∀ pair ∈ L, p pair.1 ↔ q pair.2) (y : ℕ) :
    ∀ pair ∈ myhillBwdStep g L y, p pair.1 ↔ q pair.2 := by
  have hL_swap : ∀ pair ∈ L.map Prod.swap, q pair.1 ↔ p pair.2 := fun pair hpair ↦ by
    rcases List.mem_map.mp hpair with ⟨orig, horig, rfl⟩; exact (hL orig horig).symm
  intro pair hpair; rw [myhillBwdStep_def] at hpair
  rcases List.mem_map.mp hpair with ⟨sw, hsw, rfl⟩
  exact (forall_mem_myhillFwdStep_iff hqg hL_swap y sw hsw).symm

/-! ### Staged Back-and-Forth Table `myhillTable` -/

/-- Stage `n` of Myhill's back-and-forth partial correspondence on `ℕ`: empty at stage `0`, and
extended at stage `n + 1` by `myhillFwdStep f · n` followed by `myhillBwdStep g · n`. -/
def myhillTable (f g : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => myhillBwdStep g (myhillFwdStep f (myhillTable f g n) n) n

/-- Untagged primitive-recursor characterization of `Equiv.myhillTable`. -/
lemma myhillTable_def (f g : ℕ → ℕ) (n : ℕ) :
    myhillTable f g n = Nat.rec [] (fun k L ↦ myhillBwdStep g (myhillFwdStep f L k) k) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [myhillTable, ih]

/-- Stage `0` of `Equiv.myhillTable` is `[]`. -/
@[simp, grind =] theorem myhillTable_zero (f g : ℕ → ℕ) : myhillTable f g 0 = [] := by rfl

/-- Stage `n + 1` of `Equiv.myhillTable` performs one forward step and one backward step at `n`. -/
@[simp, grind =] theorem myhillTable_succ (f g : ℕ → ℕ) (n : ℕ) :
    myhillTable f g (n + 1) = myhillBwdStep g (myhillFwdStep f (myhillTable f g n) n) n := by rfl

/-- Prefix monotonicity: for `m ≤ n`, `myhillTable f g m <+: myhillTable f g n`. -/
theorem prefix_myhillTable {f g : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    myhillTable f g m <+: myhillTable f g n := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hmn; exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · exact (ih hle).trans ((prefix_myhillFwdStep f (myhillTable f g n) n).trans
        (prefix_myhillBwdStep g _ n))
    · exact List.prefix_rfl

/-- For injective `f, g`, every stage `Equiv.myhillTable f g n` has duplicate-free coordinates. -/
theorem nodup_myhillTable {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (n : ℕ) :
    ((myhillTable f g n).map Prod.fst).Nodup ∧ ((myhillTable f g n).map Prod.snd).Nodup := by
  induction n with
  | zero => exact ⟨List.nodup_nil, List.nodup_nil⟩
  | succ n ih =>
    have hM₁ := nodup_map_fst_myhillFwdStep (f := f) ih.1 n
    have hM₂ := nodup_map_snd_myhillFwdStep hf ih.1 ih.2 n
    exact ⟨nodup_map_fst_myhillBwdStep hg hM₁ hM₂ n, nodup_map_snd_myhillBwdStep hM₂ n⟩

/-- Stage `n + 1` of `Equiv.myhillTable` covers `n` in its domain `map Prod.fst`. -/
theorem mem_map_fst_myhillTable_succ (f g : ℕ → ℕ) (n : ℕ) :
    n ∈ (myhillTable f g (n + 1)).map Prod.fst :=
  ((prefix_myhillBwdStep g (myhillFwdStep f (myhillTable f g n) n) n).map Prod.fst).subset
    (mem_map_fst_myhillFwdStep_self f (myhillTable f g n) n)

/-- Stage `n + 1` of `Equiv.myhillTable` covers `n` in its range `map Prod.snd`. -/
theorem mem_map_snd_myhillTable_succ (f g : ℕ → ℕ) (n : ℕ) :
    n ∈ (myhillTable f g (n + 1)).map Prod.snd :=
  mem_map_snd_myhillBwdStep_self g (myhillFwdStep f (myhillTable f g n) n) n

/-- Stage coverage in the domain: for every `k < n`, `k ∈ (myhillTable f g n).map Prod.fst`. -/
theorem mem_map_fst_myhillTable_of_lt {f g : ℕ → ℕ} {k n : ℕ} (hkn : k < n) :
    k ∈ (myhillTable f g n).map Prod.fst :=
  ((prefix_myhillTable (f := f) (g := g) (Nat.succ_le_of_lt hkn)).map Prod.fst).subset
    (mem_map_fst_myhillTable_succ f g k)

/-- Stage coverage in the range: for every `k < n`, `k ∈ (myhillTable f g n).map Prod.snd`. -/
theorem mem_map_snd_myhillTable_of_lt {f g : ℕ → ℕ} {k n : ℕ} (hkn : k < n) :
    k ∈ (myhillTable f g n).map Prod.snd :=
  ((prefix_myhillTable (f := f) (g := g) (Nat.succ_le_of_lt hkn)).map Prod.snd).subset
    (mem_map_snd_myhillTable_succ f g k)

/-- If `f` and `g` intertwine `p` and `q`, every pair in `Equiv.myhillTable f g n` satisfies
`p pair.1 ↔ q pair.2`. -/
theorem forall_mem_myhillTable_iff {f g : ℕ → ℕ} {p q : ℕ → Prop}
    (hpf : ∀ a, p a ↔ q (f a)) (hqg : ∀ b, q b ↔ p (g b)) (n : ℕ) :
    ∀ pair ∈ myhillTable f g n, p pair.1 ↔ q pair.2 := by
  induction n with
  | zero => simp
  | succ n ih => exact forall_mem_myhillBwdStep_iff hqg (forall_mem_myhillFwdStep_iff hpf ih n) n

/-! ### Constructive Primitive-Recursive Bijection `Equiv.myhillNat` -/

/-- Forward lookup in `myhillTable f g (x + 1)` always succeeds by stage coverage. -/
theorem isSome_find?_fst_myhillTable_succ (f g : ℕ → ℕ) (x : ℕ) :
    ((myhillTable f g (x + 1)).find? (fun p ↦ p.1 == x)).isSome = true := by
  rw [List.find?_isSome]
  rcases List.mem_map.mp (mem_map_fst_myhillTable_succ f g x) with ⟨p, hp, hp₁⟩
  exact ⟨p, hp, beq_iff_eq.mpr hp₁⟩

/-- Backward lookup in `myhillTable f g (y + 1)` always succeeds by stage coverage. -/
theorem isSome_find?_snd_myhillTable_succ (f g : ℕ → ℕ) (y : ℕ) :
    ((myhillTable f g (y + 1)).find? (fun p ↦ p.2 == y)).isSome = true := by
  rw [List.find?_isSome]
  rcases List.mem_map.mp (mem_map_snd_myhillTable_succ f g y) with ⟨p, hp, hp₂⟩
  exact ⟨p, hp, beq_iff_eq.mpr hp₂⟩

private def myhillFwd (f g : ℕ → ℕ) (x : ℕ) : ℕ :=
  (((myhillTable f g (x + 1)).find? (fun p ↦ p.1 == x)).get
    (isSome_find?_fst_myhillTable_succ f g x)).2

private def myhillBwd (f g : ℕ → ℕ) (y : ℕ) : ℕ :=
  (((myhillTable f g (y + 1)).find? (fun p ↦ p.2 == y)).get
    (isSome_find?_snd_myhillTable_succ f g y)).1

private lemma find?_fst_eq_some_of_isSome {L : List (ℕ × ℕ)} {x : ℕ}
    (h : (L.find? (fun p ↦ p.1 == x)).isSome = true) :
    L.find? (fun p ↦ p.1 == x) = some (x, ((L.find? (fun p ↦ p.1 == x)).get h).2) := by
  have hsome : L.find? (fun p ↦ p.1 == x) = some ((L.find? (fun p ↦ p.1 == x)).get h) :=
    (Option.some_get h).symm
  exact hsome.trans (congrArg some (Prod.ext (mem_and_eq_of_find?_fst hsome).2 rfl))

private lemma find?_snd_eq_some_of_isSome {L : List (ℕ × ℕ)} {y : ℕ}
    (h : (L.find? (fun p ↦ p.2 == y)).isSome = true) :
    L.find? (fun p ↦ p.2 == y) = some (((L.find? (fun p ↦ p.2 == y)).get h).1, y) := by
  have hsome : L.find? (fun p ↦ p.2 == y) = some ((L.find? (fun p ↦ p.2 == y)).get h) :=
    (Option.some_get h).symm
  exact hsome.trans (congrArg some (Prod.ext rfl (mem_and_eq_of_find?_snd hsome).2))

private lemma eq_of_mem_myhillTable_fst {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {m n x y₁ y₂ : ℕ}
    (h₁ : (x, y₁) ∈ myhillTable f g m) (h₂ : (x, y₂) ∈ myhillTable f g n) : y₁ = y₂ :=
  (Prod.mk.inj (List.inj_on_of_nodup_map (nodup_myhillTable hf hg (max m n)).1
    ((prefix_myhillTable (f := f) (g := g) (Nat.le_max_left m n)).subset h₁)
    ((prefix_myhillTable (f := f) (g := g) (Nat.le_max_right m n)).subset h₂) rfl)).2

private lemma eq_of_mem_myhillTable_snd {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {m n x₁ x₂ y : ℕ}
    (h₁ : (x₁, y) ∈ myhillTable f g m) (h₂ : (x₂, y) ∈ myhillTable f g n) : x₁ = x₂ :=
  (Prod.mk.inj (List.inj_on_of_nodup_map (nodup_myhillTable hf hg (max m n)).2
    ((prefix_myhillTable (f := f) (g := g) (Nat.le_max_left m n)).subset h₁)
    ((prefix_myhillTable (f := f) (g := g) (Nat.le_max_right m n)).subset h₂) rfl)).1

/-- Explicit constructive bijection `ℕ ≃ ℕ` synthesized from injective maps `f g : ℕ → ℕ` via
Myhill's staged back-and-forth table `Equiv.myhillTable`: `toFun x` looks up the partner of `x` at
stage `x + 1`, and `invFun y` looks up the preimage partner of `y` at stage `y + 1`. -/
def myhillNat {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) : ℕ ≃ ℕ where
  toFun := myhillFwd f g
  invFun := myhillBwd f g
  left_inv x :=
    eq_of_mem_myhillTable_snd hf hg
      (List.mem_of_find?_eq_some
        (find?_snd_eq_some_of_isSome (isSome_find?_snd_myhillTable_succ f g (myhillFwd f g x))))
      (List.mem_of_find?_eq_some
        (find?_fst_eq_some_of_isSome (isSome_find?_fst_myhillTable_succ f g x)))
  right_inv y :=
    eq_of_mem_myhillTable_fst hf hg
      (List.mem_of_find?_eq_some
        (find?_fst_eq_some_of_isSome (isSome_find?_fst_myhillTable_succ f g (myhillBwd f g y))))
      (List.mem_of_find?_eq_some
        (find?_snd_eq_some_of_isSome (isSome_find?_snd_myhillTable_succ f g y)))

/-- Untagged forward evaluation formula for `Equiv.myhillNat`. -/
lemma myhillNat_def {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) (x : ℕ) :
    Equiv.myhillNat hf hg x =
      (((myhillTable f g (x + 1)).find? (fun p ↦ p.1 == x)).get
        (isSome_find?_fst_myhillTable_succ f g x)).2 := by rfl

/-- Untagged inverse evaluation formula for `(Equiv.myhillNat hf hg).symm`. -/
lemma myhillNat_symm_def {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (y : ℕ) :
    (Equiv.myhillNat hf hg).symm y =
      (((myhillTable f g (y + 1)).find? (fun p ↦ p.2 == y)).get
        (isSome_find?_snd_myhillTable_succ f g y)).1 := by rfl

/-- For every `x : ℕ`, `(x, Equiv.myhillNat hf hg x)` belongs to `myhillTable f g (x + 1)`. -/
theorem mem_myhillTable_succ_myhillNat {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : ℕ) :
    (x, Equiv.myhillNat hf hg x) ∈ myhillTable f g (x + 1) :=
  List.mem_of_find?_eq_some (find?_fst_eq_some_of_isSome (isSome_find?_fst_myhillTable_succ f g x))

/-- For every `y : ℕ`, `((Equiv.myhillNat hf hg).symm y, y)` lies in `myhillTable f g (y + 1)`. -/
theorem mem_myhillTable_succ_myhillNat_symm {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (y : ℕ) :
    ((Equiv.myhillNat hf hg).symm y, y) ∈ myhillTable f g (y + 1) :=
  List.mem_of_find?_eq_some (find?_snd_eq_some_of_isSome (isSome_find?_snd_myhillTable_succ f g y))

/-- For every `x : ℕ`, `(x, Equiv.myhillNat hf hg x)` belongs to the joint stage
`myhillTable f g (max x (Equiv.myhillNat hf hg x) + 1)`. -/
theorem mem_myhillTable_max_succ_myhillNat {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : ℕ) :
    (x, Equiv.myhillNat hf hg x) ∈ myhillTable f g (max x (Equiv.myhillNat hf hg x) + 1) :=
  (prefix_myhillTable (f := f) (g := g)
    (Nat.succ_le_succ (Nat.le_max_left x (Equiv.myhillNat hf hg x)))).subset
    (mem_myhillTable_succ_myhillNat hf hg x)

/-- Any pair `(x, y) ∈ myhillTable f g n` determines `Equiv.myhillNat hf hg x = y`. -/
theorem myhillNat_apply_eq_of_mem_myhillTable {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {n x y : ℕ} (h : (x, y) ∈ myhillTable f g n) :
    Equiv.myhillNat hf hg x = y :=
  eq_of_mem_myhillTable_fst hf hg (mem_myhillTable_succ_myhillNat hf hg x) h

/-- Any pair `(x, y) ∈ myhillTable f g n` determines `(Equiv.myhillNat hf hg).symm y = x`. -/
theorem myhillNat_symm_apply_eq_of_mem_myhillTable {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {n x y : ℕ} (h : (x, y) ∈ myhillTable f g n) :
    (Equiv.myhillNat hf hg).symm y = x :=
  eq_of_mem_myhillTable_snd hf hg (mem_myhillTable_succ_myhillNat_symm hf hg y) h

/-- Graph characterization: `Equiv.myhillNat hf hg x = y` iff `(x, y)` appears in some stage of
`Equiv.myhillTable f g`. -/
theorem exists_mem_myhillTable_iff {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (x y : ℕ) :
    (∃ n, (x, y) ∈ myhillTable f g n) ↔ Equiv.myhillNat hf hg x = y :=
  ⟨fun ⟨_, hn⟩ ↦ myhillNat_apply_eq_of_mem_myhillTable hf hg hn,
    fun h ↦ ⟨x + 1, h ▸ mem_myhillTable_succ_myhillNat hf hg x⟩⟩

/-- Searching `myhillTable f g (x + 1)` by first coordinate `x` yields
`some (x, Equiv.myhillNat hf hg x)`. -/
@[grind =] theorem find?_fst_myhillTable_succ {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : ℕ) :
    (myhillTable f g (x + 1)).find? (fun p ↦ p.1 == x) = some (x, Equiv.myhillNat hf hg x) :=
  (find?_fst_eq_some_of_isSome (isSome_find?_fst_myhillTable_succ f g x)).trans
    (congrArg (fun z ↦ some (x, z)) (myhillNat_def hf hg x).symm)

/-- Searching `myhillTable f g (y + 1)` by second coordinate `y` yields
`some ((Equiv.myhillNat hf hg).symm y, y)`. -/
@[grind =] theorem find?_snd_myhillTable_succ {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (y : ℕ) :
    (myhillTable f g (y + 1)).find? (fun p ↦ p.2 == y) =
      some ((Equiv.myhillNat hf hg).symm y, y) :=
  (find?_snd_eq_some_of_isSome (isSome_find?_snd_myhillTable_succ f g y)).trans
    (congrArg (fun z ↦ some (z, y)) (myhillNat_symm_def hf hg y).symm)

/-- Association-list lookup `List.lookup x` in `myhillTable f g (x + 1)` returns
`some (Equiv.myhillNat hf hg x)`. -/
@[grind =] theorem lookup_myhillTable_succ {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : ℕ) :
    (myhillTable f g (x + 1)).lookup x = some (Equiv.myhillNat hf hg x) := by
  have hlookup : ∀ L : List (ℕ × ℕ), L.lookup x = (L.find? (fun p ↦ p.1 == x)).map Prod.snd := by
    intro L; induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.lookup_cons, List.find?_cons, Bool.beq_comm (a := x)]
      cases p.1 == x <;> simp [ih]
  rw [hlookup, find?_fst_myhillTable_succ hf hg x]; rfl

/-- At `0`, `Equiv.myhillNat hf hg` evaluates to `f 0` since stage `1` inserts `(0, f 0)`. -/
theorem myhillNat_zero {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    Equiv.myhillNat hf hg 0 = f 0 :=
  myhillNat_apply_eq_of_mem_myhillTable hf hg (n := 1)
    ((prefix_myhillBwdStep g (myhillFwdStep f (myhillTable f g 0) 0) 0).subset (by simp))

/-- **Predicate transport for `Equiv.myhillNat`**: if `f` and `g` intertwine predicates `p` and `q`
on `ℕ`, then `Equiv.myhillNat hf hg` transports `p` to `q` at every `x : ℕ`. -/
theorem myhillNat_iff {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    {p q : ℕ → Prop} (hpf : ∀ x, p x ↔ q (f x)) (hqg : ∀ y, q y ↔ p (g y)) (x : ℕ) :
    p x ↔ q (Equiv.myhillNat hf hg x) :=
  forall_mem_myhillTable_iff hpf hqg (x + 1) (x, Equiv.myhillNat hf hg x)
    (mem_myhillTable_succ_myhillNat hf hg x)

/-- Inverse predicate transport for `(Equiv.myhillNat hf hg).symm`. -/
theorem myhillNat_symm_iff {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    {p q : ℕ → Prop} (hpf : ∀ x, p x ↔ q (f x)) (hqg : ∀ y, q y ↔ p (g y)) (y : ℕ) :
    q y ↔ p ((Equiv.myhillNat hf hg).symm y) :=
  (forall_mem_myhillTable_iff hpf hqg (y + 1) ((Equiv.myhillNat hf hg).symm y, y)
    (mem_myhillTable_succ_myhillNat_symm hf hg y)).symm

/-- When `f, g` are forward and inverse maps of `e : ℕ ≃ ℕ`, `Equiv.myhillNat` recovers `e`. -/
theorem myhillNat_of_equiv (e : ℕ ≃ ℕ) : Equiv.myhillNat e.injective e.symm.injective = e := by
  ext x
  exact (myhillNat_iff e.injective e.symm.injective (p := fun a ↦ e a = e x)
    (q := fun b ↦ b = e x) (fun _ ↦ Iff.rfl) (fun b ↦ by simp) x).mp rfl

/-- On the identity injections on `ℕ`, `Equiv.myhillNat` reduces to `Equiv.refl ℕ`. -/
@[simp, grind =] theorem myhillNat_id :
    Equiv.myhillNat (Function.injective_id (α := ℕ)) (Function.injective_id (α := ℕ)) =
      Equiv.refl ℕ :=
  myhillNat_of_equiv (Equiv.refl ℕ)

/-! ### Primitive Recursiveness and Computability of `Equiv.myhillNat` -/

private lemma primrec_find_fst :
    Primrec₂ (fun (L : List (ℕ × ℕ)) (x : ℕ) ↦ L.find? (fun p ↦ p.1 == x)) :=
  (Primrec.list_find? Primrec.fst
    (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂).to₂

private lemma primrec_find_snd :
    Primrec₂ (fun (L : List (ℕ × ℕ)) (y : ℕ) ↦ L.find? (fun p ↦ p.2 == y)) :=
  (Primrec.list_find? Primrec.fst
    (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂).to₂

private lemma primrecRel_mem_map_fst :
    PrimrecRel (fun (L : List (ℕ × ℕ)) (x : ℕ) ↦ x ∈ L.map Prod.fst) :=
  (Primrec₂.primrecRel (R := fun (L : List (ℕ × ℕ)) (x : ℕ) ↦
      (L.find? (fun p ↦ p.1 == x)).isSome = true)
    ((Primrec.option_isSome.comp primrec_find_fst).to₂.of_eq fun L x ↦ by simp)).of_eq
    fun L x ↦ by simp [List.find?_isSome]

private lemma primrec_map_swap : Primrec (List.map (@Prod.swap ℕ ℕ)) :=
  Primrec.list_map Primrec.id
    ((Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂.of_eq
      fun _ ⟨_, _⟩ ↦ rfl)

private lemma primrec_myhillFwdStep {f : ℕ → ℕ} (hfp : Primrec f) : Primrec₂ (myhillFwdStep f) := by
  have hstep : Primrec₂ (fun (L : List (ℕ × ℕ)) (y : ℕ) ↦
      match L.find? (fun p ↦ p.2 == y) with | some p => f p.1 | none => y) :=
    (Primrec.option_casesOn primrec_find_snd Primrec.snd
      (hfp.comp (Primrec.fst.comp Primrec.snd)).to₂).to₂.of_eq fun L y ↦ by
      dsimp only; cases L.find? (fun p ↦ p.2 == y) <;> rfl
  have hchase : Primrec (fun a : List (ℕ × ℕ) × ℕ ↦ myhillChase f a.1 (f a.2) a.1.length) :=
    (Primrec.nat_iterate (Primrec.list_length.comp Primrec.fst) (hfp.comp Primrec.snd)
      (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun ⟨L, x⟩ ↦
      (myhillChase_def f L (f x) L.length).symm
  exact (Primrec.ite primrecRel_mem_map_fst Primrec.fst
    (Primrec.list_concat.comp Primrec.fst (Primrec.pair Primrec.snd hchase))).to₂.of_eq
    fun L x ↦ (myhillFwdStep_def f L x).symm

private lemma primrec_myhillBwdStep {g : ℕ → ℕ} (hgp : Primrec g) : Primrec₂ (myhillBwdStep g) :=
  (primrec_map_swap.comp
    ((primrec_myhillFwdStep hgp).comp (primrec_map_swap.comp Primrec.fst) Primrec.snd)).to₂.of_eq
    fun L y ↦ (myhillBwdStep_def g L y).symm

private lemma primrec_myhillTable {f g : ℕ → ℕ} (hfp : Primrec f) (hgp : Primrec g) :
    Primrec (myhillTable f g) :=
  (Primrec.nat_rec₁ [] (((primrec_myhillBwdStep hgp).comp
    ((primrec_myhillFwdStep hfp).comp Primrec.snd Primrec.fst) Primrec.fst).to₂)).of_eq
    fun n ↦ (myhillTable_def f g n).symm

/-- **Primitive recursiveness of `Equiv.myhillNat`**: when `f, g : ℕ → ℕ` are primitive recursive,
both `Equiv.myhillNat hf hg` and `(Equiv.myhillNat hf hg).symm` are primitive recursive. -/
theorem primrec_myhillNat {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfp : Primrec f) (hgp : Primrec g) :
    Primrec (Equiv.myhillNat hf hg) ∧ Primrec (Equiv.myhillNat hf hg).symm := by
  have htable := primrec_myhillTable hfp hgp
  have hfind₁ : Primrec (fun x : ℕ ↦ (myhillTable f g (x + 1)).find? (fun p ↦ p.1 == x)) :=
    primrec_find_fst.comp (htable.comp Primrec.succ) Primrec.id
  have hfind₂ : Primrec (fun y : ℕ ↦ (myhillTable f g (y + 1)).find? (fun p ↦ p.2 == y)) :=
    primrec_find_snd.comp (htable.comp Primrec.succ) Primrec.id
  exact ⟨(Primrec.snd.comp (Primrec.option_get hfind₁)).of_eq fun x ↦ (myhillNat_def hf hg x).symm,
    (Primrec.fst.comp (Primrec.option_get hfind₂)).of_eq fun y ↦ (myhillNat_symm_def hf hg y).symm⟩

private lemma computable_myhillFwdStep {f : ℕ → ℕ} (hfc : _root_.Computable f) :
    Computable₂ (myhillFwdStep f) := by
  have hstep : Computable₂ (fun (L : List (ℕ × ℕ)) (y : ℕ) ↦
      match L.find? (fun p ↦ p.2 == y) with | some p => f p.1 | none => y) :=
    Computable₂.mk <|
      (_root_.Computable.option_casesOn primrec_find_snd.to_comp _root_.Computable.snd
        (hfc.comp (_root_.Computable.fst.comp _root_.Computable.snd)).to₂).of_eq fun ⟨L, y⟩ ↦ by
        dsimp only; cases L.find? (fun p ↦ p.2 == y) <;> rfl
  have hchase : _root_.Computable (fun a : List (ℕ × ℕ) × ℕ ↦
      myhillChase f a.1 (f a.2) a.1.length) :=
    (_root_.Computable.nat_rec (Primrec.list_length.to_comp.comp _root_.Computable.fst)
      (hfc.comp _root_.Computable.snd)
      (hstep.comp (_root_.Computable.fst.comp _root_.Computable.fst)
        (_root_.Computable.snd.comp _root_.Computable.snd)).to₂).of_eq fun ⟨L, x⟩ ↦ by
      dsimp only
      induction L.length with
      | zero => rfl
      | succ k ih => rw [myhillChase_succ, ← ih]; rfl
  exact (_root_.Computable.cond primrecRel_mem_map_fst.decide.to_comp _root_.Computable.fst
    (_root_.Computable.list_concat.comp _root_.Computable.fst
      (_root_.Computable.pair _root_.Computable.snd hchase))).of_eq fun ⟨L, x⟩ ↦
    if hx : x ∈ L.map Prod.fst then by simp [hx] else by simp [hx]

private lemma computable_myhillBwdStep {g : ℕ → ℕ} (hgc : _root_.Computable g) :
    Computable₂ (myhillBwdStep g) :=
  (primrec_map_swap.to_comp.comp
    ((computable_myhillFwdStep hgc).comp (primrec_map_swap.to_comp.comp _root_.Computable.fst)
      _root_.Computable.snd)).of_eq fun ⟨L, y⟩ ↦ (myhillBwdStep_def g L y).symm

private lemma computable_myhillTable {f g : ℕ → ℕ} (hfc : _root_.Computable f)
    (hgc : _root_.Computable g) : _root_.Computable (myhillTable f g) :=
  (_root_.Computable.nat_rec _root_.Computable.id (_root_.Computable.const [])
    (((computable_myhillBwdStep hgc).comp
      ((computable_myhillFwdStep hfc).comp (_root_.Computable.snd.comp _root_.Computable.snd)
        (_root_.Computable.fst.comp _root_.Computable.snd))
      (_root_.Computable.fst.comp _root_.Computable.snd)).to₂)).of_eq
    fun n ↦ (myhillTable_def f g n).symm

/-- **Computability of `Equiv.myhillNat`**: when the injections `f, g : ℕ → ℕ` are computable,
`Equiv.myhillNat hf hg` is a computable bijection (`Equiv.Computable`). -/
theorem computable_myhillNat {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfc : _root_.Computable f) (hgc : _root_.Computable g) :
    (Equiv.myhillNat hf hg).Computable := by
  have htable := computable_myhillTable hfc hgc
  have hfind₁ : _root_.Computable (fun x : ℕ ↦
      (myhillTable f g (x + 1)).find? (fun p ↦ p.1 == x)) :=
    primrec_find_fst.to_comp.comp (htable.comp _root_.Computable.succ) _root_.Computable.id
  have hfind₂ : _root_.Computable (fun y : ℕ ↦
      (myhillTable f g (y + 1)).find? (fun p ↦ p.2 == y)) :=
    primrec_find_snd.to_comp.comp (htable.comp _root_.Computable.succ) _root_.Computable.id
  exact ⟨(_root_.Computable.snd.comp
      (_root_.Computable.option_getD hfind₁ (_root_.Computable.const (0, 0)))).of_eq
      fun x ↦ by rw [find?_fst_myhillTable_succ hf hg x]; rfl,
    (_root_.Computable.fst.comp
      (_root_.Computable.option_getD hfind₂ (_root_.Computable.const (0, 0)))).of_eq
      fun y ↦ by rw [find?_snd_myhillTable_succ hf hg y]; rfl⟩

private def myhillDenumerableLift {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) : α ≃ β :=
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  (eα.trans (Equiv.myhillNat (eβ.injective.comp (hf.comp eα.symm.injective))
    (eα.injective.comp (hg.comp eβ.symm.injective)))).trans eβ.symm

private lemma myhillDenumerableLift_iff {α β : Type*} [Denumerable α] [Denumerable β]
    {p : α → Prop} {q : β → Prop} {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpf : ∀ a, p a ↔ q (f a)) (hqg : ∀ b, q b ↔ p (g b)) (a : α) :
    p a ↔ q (myhillDenumerableLift hf hg a) := by
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  have hp' : ∀ x, p (eα.symm x) ↔ q (eβ.symm (eβ (f (eα.symm x)))) := fun x ↦ by
    simpa using hpf (eα.symm x)
  have hq' : ∀ y, q (eβ.symm y) ↔ p (eα.symm (eα (g (eβ.symm y)))) := fun y ↦ by
    simpa using hqg (eβ.symm y)
  simpa [myhillDenumerableLift, eα, eβ] using
    myhillNat_iff (eβ.injective.comp (hf.comp eα.symm.injective))
      (eα.injective.comp (hg.comp eβ.symm.injective))
      (p := fun x ↦ p (eα.symm x)) (q := fun y ↦ q (eβ.symm y)) hp' hq' (eα a)

/-- **Primitive-recursive Myhill Isomorphism Theorem on denumerable types**: if `p : α → Prop` and
`q : β → Prop` on denumerable types are intertwined by primitive recursive injections `f : α → β`
and `g : β → α`, there exists `e : α ≃ β` with `Primrec e ∧ Primrec e.symm` and
`∀ a, p a ↔ q (e a)`. -/
theorem exists_primrec_equiv_of_injective {α β : Type*} [Denumerable α] [Denumerable β]
    {p : α → Prop} {q : β → Prop} {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfp : Primrec f) (hgp : Primrec g)
    (hpf : ∀ a, p a ↔ q (f a)) (hqg : ∀ b, q b ↔ p (g b)) :
    ∃ e : α ≃ β, (Primrec e ∧ Primrec e.symm) ∧ ∀ a, p a ↔ q (e a) := by
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  obtain ⟨he₁, he₂⟩ := primrec_myhillNat
    (eβ.injective.comp (hf.comp eα.symm.injective))
    (eα.injective.comp (hg.comp eβ.symm.injective))
    (Primrec.encode.comp (hfp.comp (Primrec.ofNat α)))
    (Primrec.encode.comp (hgp.comp (Primrec.ofNat β)))
  exact ⟨myhillDenumerableLift hf hg,
    ⟨(Primrec.ofNat β).comp (he₁.comp Primrec.encode),
      (Primrec.ofNat α).comp (he₂.comp Primrec.encode)⟩,
    myhillDenumerableLift_iff hf hg hpf hqg⟩

end Equiv

/-! ### Myhill's Isomorphism Theorem on Arbitrary Denumerable Types -/

/-- **Myhill's Isomorphism Theorem (forward direction)**: if predicates `p : α → Prop` and
`q : β → Prop` on denumerable types satisfy `OneOneEquiv p q`, then there exists a computable
bijection `e : α ≃ β` (`e.Computable`) such that `∀ a, p a ↔ q (e a)`. -/
theorem OneOneEquiv.exists_computable_equiv {α β : Type*} [Denumerable α] [Denumerable β]
    {p : α → Prop} {q : β → Prop} (h : OneOneEquiv p q) :
    ∃ e : α ≃ β, e.Computable ∧ ∀ a, p a ↔ q (e a) := by
  rcases h with ⟨⟨f₀, hf₀c, hf₀i, hf₀p⟩, ⟨g₀, hg₀c, hg₀i, hg₀q⟩⟩
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  have heNat := Equiv.computable_myhillNat
    (eβ.injective.comp (hf₀i.comp eα.symm.injective))
    (eα.injective.comp (hg₀i.comp eβ.symm.injective))
    ((Computable.eqv β).1.comp (hf₀c.comp (Computable.eqv α).2))
    ((Computable.eqv α).1.comp (hg₀c.comp (Computable.eqv β).2))
  exact ⟨Equiv.myhillDenumerableLift hf₀i hg₀i,
    ((Computable.eqv α).trans heNat).trans (Computable.eqv β).symm,
    Equiv.myhillDenumerableLift_iff hf₀i hg₀i hf₀p hg₀q⟩

/-- **Myhill's Isomorphism Theorem**: two predicates `p : α → Prop` and `q : β → Prop` on
denumerable types are one-one equivalent (`OneOneEquiv p q`) if and only if there exists a
computable bijection `e : α ≃ β` transporting `p` to `q` (`∀ a, p a ↔ q (e a)`). -/
theorem oneOneEquiv_iff_exists_computable_equiv {α β : Type*} [Denumerable α] [Denumerable β]
    {p : α → Prop} {q : β → Prop} :
    OneOneEquiv p q ↔ ∃ e : α ≃ β, e.Computable ∧ ∀ a, p a ↔ q (e a) :=
  ⟨OneOneEquiv.exists_computable_equiv, fun ⟨e, he, hpq⟩ ↦
    ⟨⟨e, he.1, e.injective, hpq⟩,
      ⟨e.symm, he.2, e.symm.injective, fun b ↦ by simpa using (hpq (e.symm b)).symm⟩⟩⟩

/-- **Myhill's Isomorphism Theorem for sets**: subsets `A : Set α` and `B : Set β` of denumerable
types satisfy `OneOneEquiv (· ∈ A) (· ∈ B)` if and only if there exists a computable bijection
`e : α ≃ β` mapping `A` onto `B` (`e '' A = B`). -/
theorem oneOneEquiv_mem_iff_exists_computable_equiv {α β : Type*} [Denumerable α] [Denumerable β]
    {A : Set α} {B : Set β} :
    OneOneEquiv (· ∈ A) (· ∈ B) ↔ ∃ e : α ≃ β, e.Computable ∧ e '' A = B := by
  rw [oneOneEquiv_iff_exists_computable_equiv]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · ext b
    exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (h a).mp ha,
      fun hb ↦ ⟨e.symm b, (h (e.symm b)).mpr (by simpa using hb), e.apply_symm_apply b⟩⟩
  · rw [← h, e.injective.mem_set_image]

/-! ### Non-Vacuity and Separation Witnesses on `ℕ` -/

/-- Positive non-vacuity witness on `ℕ`: the distinct infinite coinfinite sets `{n : ℕ | 2 ∣ n}`
and `{n : ℕ | 4 ∣ n}` are one-one equivalent via non-surjective reductions, hence admit a
computable permutation `e : ℕ ≃ ℕ` with `e '' {n : ℕ | 2 ∣ n} = {n : ℕ | 4 ∣ n}`. -/
theorem oneOneEquiv_even_mulFour :
    OneOneEquiv (· ∈ ({n : ℕ | 2 ∣ n} : Set ℕ)) (· ∈ ({n : ℕ | 4 ∣ n} : Set ℕ)) := by
  refine ⟨⟨fun n ↦ 2 * n, Primrec.nat_double.to_comp, fun m n (h : 2 * m = 2 * n) ↦ by omega,
    fun n ↦ by change 2 ∣ n ↔ 4 ∣ 2 * n; simp only [Nat.dvd_iff_mod_eq_zero]; omega⟩, ?_⟩
  let g : ℕ → ℕ := fun n ↦ if n % 4 = 0 then 2 * n else 2 * n + 1
  have hrel : PrimrecPred (fun n : ℕ ↦ n % 4 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 4)) (Primrec.const 0)
  have hgi : Function.Injective g := fun m n hmn ↦ by
    dsimp only [g] at hmn; split_ifs at hmn <;> omega
  refine ⟨g, (Primrec.ite hrel Primrec.nat_double Primrec.nat_double_succ).to_comp, hgi, fun n ↦ ?_⟩
  change 4 ∣ n ↔ 2 ∣ (if n % 4 = 0 then 2 * n else 2 * n + 1)
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> omega

/-- Active computable-bijection witness extracted from `oneOneEquiv_even_mulFour` via
`oneOneEquiv_mem_iff_exists_computable_equiv`. -/
theorem exists_computable_equiv_even_mulFour :
    ∃ e : ℕ ≃ ℕ, e.Computable ∧ e '' {n : ℕ | 2 ∣ n} = {n : ℕ | 4 ∣ n} :=
  oneOneEquiv_mem_iff_exists_computable_equiv.mp oneOneEquiv_even_mulFour

/-- Negative non-vacuity witness on `ℕ`: `∅` and `Set.univ` on `ℕ` are not one-one equivalent. -/
theorem not_oneOneEquiv_empty_univ_nat :
    ¬ OneOneEquiv (· ∈ (∅ : Set ℕ)) (· ∈ (Set.univ : Set ℕ)) := by
  rintro ⟨⟨f, _, _, hf⟩, _⟩; simpa using hf 0

/-- Negative cardinality-obstruction witness on `ℕ`: the nonempty proper subsets `{0}` and `{0, 1}`
of `ℕ` are not one-one equivalent. -/
theorem not_oneOneEquiv_singleton_pair_nat :
    ¬ OneOneEquiv (· ∈ ({0} : Set ℕ)) (· ∈ ({0, 1} : Set ℕ)) := by
  rintro ⟨_, ⟨g, _, hgi, hg⟩⟩
  have hg0 : g 0 = 0 := by simpa using (hg 0).mp (Or.inl rfl)
  have hg1 : g 1 = 0 := by simpa using (hg 1).mp (Or.inr rfl)
  exact Nat.zero_ne_one (hgi (hg0.trans hg1.symm))
