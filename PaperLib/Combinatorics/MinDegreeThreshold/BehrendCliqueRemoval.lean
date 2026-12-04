module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Behrend-Boosted Clique Lower Bound on Polynomial Removal

This module establishes the super-polynomial Behrend-type lower bound for the Fox–Wigderson
clique removal theorem: for every integer $r \ge 3$ and every density
$\gamma < (2r - 5) / (2r - 3)$, `γ` is not polynomial-removal admissible for `K_r`, whence
\[
  \frac{2r - 5}{2r - 3} \le \delta_{\mathrm{poly\text{-}rem}}(K_r).
\]

For large `m` with a `3`-AP-free subset `A ⊆ {1, ..., m - 1}` given by
`Behrend.roth_lower_bound`, the host graph `fwGraph r m K A` joins a $3$-partite Behrend triangle
core (whose sole triangles are `(x, x + a, x + 2a)` with `a ∈ A`), a $C_6$-blow-up booster with
part size `K = s * m`, and an `(r - 3)`-partite complete booster with part size `4 * K`, achieving
minimum degree `≥ γ * N`, at least `m * #A` edge-disjoint `K_r`-copies, and at most
`m * #A * N ^ (r - 3)` `r`-cliques in total.

## Main declarations

* `SimpleGraph.not_isPolyRemovalAdmissible_top_fin_of_lt`: no `γ < (2r - 5) / (2r - 3)` is
  polynomial-removal admissible for `⊤ : SimpleGraph (Fin r)` (`3 ≤ r`).
* `SimpleGraph.le_polyRemovalThreshold_top_fin`: lower bound
  `(2r - 5) / (2r - 3) ≤ (⊤ : SimpleGraph (Fin r)).polyRemovalThreshold` (`3 ≤ r`).
-/

open scoped Finset

namespace SimpleGraph

section LowerBound

/-- Core vertex type of the Behrend $3$-partite triangle gadget:
`Sum.inl x` (`x : Fin m`), `Sum.inr (Sum.inl y)` (`y : Fin (2 * m)`), and
`Sum.inr (Sum.inr z)` (`z : Fin (3 * m)`). -/
private abbrev BehrendCore (m : ℕ) : Type :=
  Fin m ⊕ Fin (2 * m) ⊕ Fin (3 * m)

/-- Full vertex type of the Fox–Wigderson Behrend-boosted host graph:
- `Sum.inl (Sum.inl c)` for Behrend $3$-partite core vertices `c : BehrendCore m`,
- `Sum.inl (Sum.inr u)` for $C_6$-blow-up booster vertices `u : Fin 6 × Fin K`,
- `Sum.inr w` for $(r - 3)$-partite booster vertices `w : Fin (r - 3) × Fin (4 * K)`. -/
private abbrev FWVerts (r m K : ℕ) : Type :=
  (BehrendCore m ⊕ Fin 6 × Fin K) ⊕ Fin (r - 3) × Fin (4 * K)

/-- Symmetric Behrend $3$-partite relation on `BehrendCore m` associated to `A : Finset ℕ`. -/
private def behrendCoreAdj {m : ℕ} (A : Finset ℕ) : BehrendCore m → BehrendCore m → Prop
  | Sum.inl x, Sum.inr (Sum.inl y) => x.1 < y.1 ∧ y.1 - x.1 ∈ A
  | Sum.inr (Sum.inl y), Sum.inl x => x.1 < y.1 ∧ y.1 - x.1 ∈ A
  | Sum.inl x, Sum.inr (Sum.inr z) => x.1 < z.1 ∧ Even (z.1 - x.1) ∧ (z.1 - x.1) / 2 ∈ A
  | Sum.inr (Sum.inr z), Sum.inl x => x.1 < z.1 ∧ Even (z.1 - x.1) ∧ (z.1 - x.1) / 2 ∈ A
  | Sum.inr (Sum.inl y), Sum.inr (Sum.inr z) => y.1 < z.1 ∧ z.1 - y.1 ∈ A
  | Sum.inr (Sum.inr z), Sum.inr (Sum.inl y) => y.1 < z.1 ∧ z.1 - y.1 ∈ A
  | _, _ => False

private lemma behrendCoreAdj_symm {m : ℕ} (A : Finset ℕ) (u v : BehrendCore m) :
    behrendCoreAdj A u v → behrendCoreAdj A v u := by
  rcases u with x | (y | z) <;> rcases v with x' | (y' | z') <;> exact id

private lemma behrendCoreAdj_irrefl {m : ℕ} (A : Finset ℕ) (u : BehrendCore m) :
    ¬ behrendCoreAdj A u u := by
  rcases u with x | (y | z) <;> exact id

/-- Adjacency of the $C_6$-blow-up on `Fin 6`: cyclic adjacency `j = i + 1 ∨ i = j + 1`. -/
private def c6IdxAdj (i j : Fin 6) : Prop :=
  j = i + 1 ∨ i = j + 1
deriving Decidable

/-- Antipodal-pair adjacency between `BehrendCore m` and `Fin 6`:
`P₀` connects to `{0, 3}`, `P₁` connects to `{2, 5}`, and `P₂` connects to `{1, 4}`.
Every `u : Fin 6` connects to at most one of `P₀, P₁, P₂`, and no cyclic edge `{u, u + 1}` of
`Fin 6` shares a common neighbor in `{P₀, P₁, P₂}` (since `{0, 3}`, `{2, 5}`, `{1, 4}` each have
cyclic distance `3`). -/
private def coreToC6Adj {m : ℕ} : BehrendCore m → Fin 6 → Prop
  | Sum.inl _, i => i = 0 ∨ i = 3
  | Sum.inr (Sum.inl _), i => i = 2 ∨ i = 5
  | Sum.inr (Sum.inr _), i => i = 1 ∨ i = 4

/-- The Fox–Wigderson Behrend-boosted simple graph on `FWVerts r m K`. -/
private def fwGraph (r m K : ℕ) (A : Finset ℕ) : SimpleGraph (FWVerts r m K) where
  Adj a b :=
    match a, b with
    | Sum.inl (Sum.inl c₁), Sum.inl (Sum.inl c₂) => behrendCoreAdj A c₁ c₂
    | Sum.inl (Sum.inl c), Sum.inl (Sum.inr u) => coreToC6Adj c u.1
    | Sum.inl (Sum.inr u), Sum.inl (Sum.inl c) => coreToC6Adj c u.1
    | Sum.inl (Sum.inr u₁), Sum.inl (Sum.inr u₂) => c6IdxAdj u₁.1 u₂.1
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr w₁, Sum.inr w₂ => w₁.1 ≠ w₂.1
  symm := ⟨by
    rintro ((c₁ | u₁) | w₁) ((c₂ | u₂) | w₂) h
    · exact behrendCoreAdj_symm A c₁ c₂ h
    · exact h
    · trivial
    · exact h
    · exact h.symm
    · trivial
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro ((c | u) | w) h
    · exact behrendCoreAdj_irrefl A c h
    · revert h
      change ¬ c6IdxAdj u.1 u.1
      generalize u.1 = i
      fin_cases i <;> decide
    · exact h rfl⟩

private def fwTagAdj : Fin 3 ⊕ Fin 6 → Fin 3 ⊕ Fin 6 → Bool
  | Sum.inl p, Sum.inl q => p != q
  | Sum.inl p, Sum.inr i =>
      if p = 0 then i == 0 || i == 3
      else if p = 1 then i == 2 || i == 5
      else i == 1 || i == 4
  | Sum.inr i, Sum.inl p =>
      if p = 0 then i == 0 || i == 3
      else if p = 1 then i == 2 || i == 5
      else i == 1 || i == 4
  | Sum.inr i, Sum.inr j => decide (c6IdxAdj i j)

private lemma fwTagAdj_triangle : ∀ t₀ t₁ t₂ : Fin 3 ⊕ Fin 6,
    fwTagAdj t₀ t₁ = true → fwTagAdj t₀ t₂ = true → fwTagAdj t₁ t₂ = true →
      t₀.isLeft = true ∧ t₁.isLeft = true ∧ t₂.isLeft = true := by
  decide

/-- No triangle in `BehrendCore m ⊕ Fin 6 × Fin K` of `fwGraph` uses any vertex of
`Fin 6 × Fin K`. -/
private lemma fwGraph_triangle_in_core {r m K : ℕ} {A : Finset ℕ}
    {v₀ v₁ v₂ : BehrendCore m ⊕ Fin 6 × Fin K}
    (h01 : (fwGraph r m K A).Adj (Sum.inl v₀) (Sum.inl v₁))
    (h02 : (fwGraph r m K A).Adj (Sum.inl v₀) (Sum.inl v₂))
    (h12 : (fwGraph r m K A).Adj (Sum.inl v₁) (Sum.inl v₂)) :
    ∃ c₀ c₁ c₂ : BehrendCore m,
      v₀ = Sum.inl c₀ ∧ v₁ = Sum.inl c₁ ∧ v₂ = Sum.inl c₂ := by
  let tag : BehrendCore m ⊕ Fin 6 × Fin K → Fin 3 ⊕ Fin 6 := fun v ↦
    match v with
    | Sum.inl (Sum.inl _) => Sum.inl 0
    | Sum.inl (Sum.inr (Sum.inl _)) => Sum.inl 1
    | Sum.inl (Sum.inr (Sum.inr _)) => Sum.inl 2
    | Sum.inr u => Sum.inr u.1
  have htag : ∀ {x y : BehrendCore m ⊕ Fin 6 × Fin K},
      (fwGraph r m K A).Adj (Sum.inl x) (Sum.inl y) → fwTagAdj (tag x) (tag y) = true := by
    intro x y hxy
    rcases x with (x₀ | (x₁ | x₂)) | ⟨i, _⟩ <;> rcases y with (y₀ | (y₁ | y₂)) | ⟨j, _⟩ <;>
      first | rfl | exact hxy.elim | exact decide_eq_true hxy | (rcases hxy with rfl | rfl <;> rfl)
  obtain ⟨hp0, hp1, hp2⟩ := fwTagAdj_triangle (tag v₀) (tag v₁) (tag v₂)
    (htag h01) (htag h02) (htag h12)
  rcases v₀ with c₀ | _ <;> [skip; simp [tag] at hp0]
  rcases v₁ with c₁ | _ <;> [skip; simp [tag] at hp1]
  rcases v₂ with c₂ | _ <;> [exact ⟨c₀, c₁, c₂, rfl, rfl, rfl⟩; simp [tag] at hp2]

/-- Behrend triangle uniqueness: when `A` is `3`-AP-free in `{1, ..., m - 1}`, any triangle in
`BehrendCore m` has the form `(x, x + a, x + 2a)` for some `a ∈ A`. -/
private lemma behrendCore_triangle_iff {m : ℕ} {A : Finset ℕ}
    (hA_free : ThreeAPFree (A : Set ℕ)) (hA_pos : ∀ a ∈ A, 0 < a)
    {x : Fin m} {y : Fin (2 * m)} {z : Fin (3 * m)} :
    (behrendCoreAdj A (Sum.inl x) (Sum.inr (Sum.inl y)) ∧
      behrendCoreAdj A (Sum.inl x) (Sum.inr (Sum.inr z)) ∧
      behrendCoreAdj A (Sum.inr (Sum.inl y)) (Sum.inr (Sum.inr z))) ↔
      ∃ a ∈ A, y.1 = x.1 + a ∧ z.1 = x.1 + 2 * a := by
  constructor
  · rintro ⟨⟨hxy, ha₁⟩, ⟨hxz, ⟨k, hk⟩, hb⟩, ⟨hyz, ha₂⟩⟩
    let a₁ := y.1 - x.1
    let b := (z.1 - x.1) / 2
    let a₂ := z.1 - y.1
    have hb_eq : 2 * b = z.1 - x.1 := by omega
    have hsum : a₁ + a₂ = b + b := by omega
    have ha₁_eq_b : a₁ = b := hA_free ha₁ hb ha₂ hsum
    exact ⟨a₁, ha₁, by omega, by omega⟩
  · rintro ⟨a, haA, hy, hz⟩
    have hapos : 0 < a := hA_pos a haA
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ⟨a, by omega⟩, ?_⟩, ⟨by omega, ?_⟩⟩
    · convert haA using 1; omega
    · convert haA using 1; omega
    · convert haA using 1; omega

/-- Any clique left-projection of size `≥ 3` inside `BehrendCore m ⊕ Fin 6 × Fin K` has size
exactly `3` and forms a Behrend triangle `(x, x + a, x + 2a)` with `a ∈ A`. -/
private lemma fwGraph_clique_core_eq {r m K : ℕ} {A : Finset ℕ}
    (hA_free : ThreeAPFree (A : Set ℕ)) (hA_pos : ∀ a ∈ A, 0 < a) (hA_lt : ∀ a ∈ A, a < m)
    {S : Finset (FWVerts r m K)} (hS : (fwGraph r m K A).IsNClique r S)
    {S_left : Finset (BehrendCore m ⊕ Fin 6 × Fin K)}
    (hS_left : ∀ v, v ∈ S_left ↔ Sum.inl v ∈ S)
    (h3_left : 3 ≤ #S_left) :
    ∃ (x : Fin m) (a : ℕ) (ha : a ∈ A),
      #S_left = 3 ∧
      S_left =
        {Sum.inl (Sum.inl x),
         Sum.inl (Sum.inr (Sum.inl ⟨x.1 + a, by have := hA_lt a ha; omega⟩)),
         Sum.inl (Sum.inr (Sum.inr ⟨x.1 + 2 * a, by have := hA_lt a ha; omega⟩))} := by
  have hmem_S : ∀ v ∈ S_left, Sum.inl v ∈ S := fun v hv ↦ (hS_left v).mp hv
  have hleft_core : ∀ v ∈ S_left, ∃ c : BehrendCore m, v = Sum.inl c := fun v hv ↦ by
    obtain ⟨T, hTS, hT2⟩ := Finset.exists_subset_card_eq (n := 2) (s := S_left.erase v)
      (by rw [Finset.card_erase_of_mem hv]; omega)
    obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp hT2
    have hv1_er : v₁ ∈ S_left.erase v := hTS (by simp)
    have hv2_er : v₂ ∈ S_left.erase v := hTS (by simp)
    obtain ⟨c₀, _, _, hc₀, _, _⟩ := fwGraph_triangle_in_core
      (hS.1 (hmem_S v hv) (hmem_S v₁ (Finset.mem_of_mem_erase hv1_er))
        (fun h ↦ (Finset.ne_of_mem_erase hv1_er).symm (Sum.inl.inj h)))
      (hS.1 (hmem_S v hv) (hmem_S v₂ (Finset.mem_of_mem_erase hv2_er))
        (fun h ↦ (Finset.ne_of_mem_erase hv2_er).symm (Sum.inl.inj h)))
      (hS.1 (hmem_S v₁ (Finset.mem_of_mem_erase hv1_er))
        (hmem_S v₂ (Finset.mem_of_mem_erase hv2_er)) (fun h ↦ hv12 (Sum.inl.inj h)))
    exact ⟨c₀, hc₀⟩
  let partIdx : BehrendCore m ⊕ Fin 6 × Fin K → Fin 3 := fun v ↦
    match v with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (Sum.inl _)) => 1
    | Sum.inl (Sum.inr (Sum.inr _)) => 2
    | Sum.inr _ => 0
  have hpart_inj : Set.InjOn partIdx (S_left : Set (BehrendCore m ⊕ Fin 6 × Fin K)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    obtain ⟨c₁, rfl⟩ := hleft_core v₁ hv₁
    obtain ⟨c₂, rfl⟩ := hleft_core v₂ hv₂
    have hadj : behrendCoreAdj A c₁ c₂ :=
      hS.1 (hmem_S _ hv₁) (hmem_S _ hv₂) (fun h ↦ hne (Sum.inl.inj h))
    rcases c₁ with x₁ | (y₁ | z₁) <;> rcases c₂ with x₂ | (y₂ | z₂)
    all_goals simp [partIdx, behrendCoreAdj] at heq hadj
  have hleft_le : #S_left ≤ 3 := by
    have h1 := Finset.card_image_of_injOn hpart_inj
    have h2 : #(S_left.image partIdx) ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    omega
  have hleft_eq3 : #S_left = 3 := by omega
  have hpart_surj : S_left.image partIdx = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn hpart_inj, hleft_eq3]
  obtain ⟨v₀, hv₀, hp₀⟩ := Finset.mem_image.mp (hpart_surj ▸ Finset.mem_univ (0 : Fin 3))
  obtain ⟨v₁, hv₁, hp₁⟩ := Finset.mem_image.mp (hpart_surj ▸ Finset.mem_univ (1 : Fin 3))
  obtain ⟨v₂, hv₂, hp₂⟩ := Finset.mem_image.mp (hpart_surj ▸ Finset.mem_univ (2 : Fin 3))
  obtain ⟨c₀, rfl⟩ := hleft_core v₀ hv₀
  obtain ⟨c₁, rfl⟩ := hleft_core v₁ hv₁
  obtain ⟨c₂, rfl⟩ := hleft_core v₂ hv₂
  obtain ⟨x, rfl⟩ : ∃ x : Fin m, c₀ = Sum.inl x := by
    rcases c₀ with x | (_ | _) <;> [exact ⟨x, rfl⟩; simp [partIdx] at hp₀; simp [partIdx] at hp₀]
  obtain ⟨y, rfl⟩ : ∃ y : Fin (2 * m), c₁ = Sum.inr (Sum.inl y) := by
    rcases c₁ with _ | (y | _) <;> [simp [partIdx] at hp₁; exact ⟨y, rfl⟩; simp [partIdx] at hp₁]
  obtain ⟨z, rfl⟩ : ∃ z : Fin (3 * m), c₂ = Sum.inr (Sum.inr z) := by
    rcases c₂ with _ | (_ | z) <;> [simp [partIdx] at hp₂; simp [partIdx] at hp₂; exact ⟨z, rfl⟩]
  obtain ⟨a, haA, hy_eq, hz_eq⟩ := (behrendCore_triangle_iff hA_free hA_pos).mp
    ⟨hS.1 (hmem_S _ hv₀) (hmem_S _ hv₁) (by simp),
     hS.1 (hmem_S _ hv₀) (hmem_S _ hv₂) (by simp),
     hS.1 (hmem_S _ hv₁) (hmem_S _ hv₂) (by simp)⟩
  rw [show y = ⟨x.1 + a, by have := hA_lt a haA; omega⟩ from Fin.ext hy_eq] at hv₁
  rw [show z = ⟨x.1 + 2 * a, by have := hA_lt a haA; omega⟩ from Fin.ext hz_eq] at hv₂
  refine ⟨x, a, haA, hleft_eq3, (Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_).symm⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hv₀
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · exact hv₁
      · exact Finset.mem_singleton.mp hv'' ▸ hv₂
  · rw [hleft_eq3]
    have hc1 := Finset.card_insert_le (Sum.inl (Sum.inl x) : BehrendCore m ⊕ Fin 6 × Fin K)
      {Sum.inl (Sum.inr (Sum.inl ⟨x.1 + a, by have := hA_lt a haA; omega⟩)),
       Sum.inl (Sum.inr (Sum.inr ⟨x.1 + 2 * a, by have := hA_lt a haA; omega⟩))}
    have hc2 := Finset.card_insert_le
      (Sum.inl (Sum.inr (Sum.inl ⟨x.1 + a, by have := hA_lt a haA; omega⟩)) :
        BehrendCore m ⊕ Fin 6 × Fin K)
      {Sum.inl (Sum.inr (Sum.inr ⟨x.1 + 2 * a, by have := hA_lt a haA; omega⟩))}
    have hc3 : #({Sum.inl (Sum.inr (Sum.inr ⟨x.1 + 2 * a, by have := hA_lt a haA; omega⟩))} :
        Finset (BehrendCore m ⊕ Fin 6 × Fin K)) = 1 := Finset.card_singleton _
    exact hc1.trans (Nat.succ_le_succ (hc2.trans (hc3 ▸ le_rfl)))

/-- Total number of `r`-cliques in `fwGraph r m K A` is at most `m * #A * (4 * K) ^ (r - 3)`
whenever `3 ≤ r` and `A` is `3`-AP-free in `{1, ..., m - 1}`. -/
private lemma card_cliqueFinset_fwGraph_le {r m K : ℕ} (hr : 3 ≤ r)
    {A : Finset ℕ} (hA_free : ThreeAPFree (A : Set ℕ))
    (hA_pos : ∀ a ∈ A, 0 < a) (hA_lt : ∀ a ∈ A, a < m)
    [DecidableRel (fwGraph r m K A).Adj] :
    #((fwGraph r m K A).cliqueFinset r) ≤ m * #A * (4 * K) ^ (r - 3) := by
  classical
  let Params := (Fin m × A) × (Fin (r - 3) → Fin (4 * K))
  let buildClique : Params → Finset (FWVerts r m K) := fun ⟨⟨x, a⟩, f⟩ ↦
    have hal : a.1 < m := hA_lt a.1 a.2
    {Sum.inl (Sum.inl (Sum.inl x)),
     Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨x.1 + a.1, by omega⟩))),
     Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨x.1 + 2 * a.1, by omega⟩)))} ∪
      Finset.univ.image fun j : Fin (r - 3) ↦ Sum.inr (j, f j)
  have hsub : (fwGraph r m K A).cliqueFinset r ⊆ Finset.univ.image buildClique := by
    intro S hS
    rw [mem_cliqueFinset_iff] at hS
    let S_left : Finset (BehrendCore m ⊕ Fin 6 × Fin K) :=
      Finset.univ.filter fun v ↦ Sum.inl v ∈ S
    let S_right : Finset (Fin (r - 3) × Fin (4 * K)) :=
      Finset.univ.filter fun w ↦ Sum.inr w ∈ S
    have hS_union : S = S_left.map Function.Embedding.inl ∪ S_right.map Function.Embedding.inr := by
      ext v; rcases v with l | w <;> simp [S_left, S_right]
    have hS_card_sum : #S_left + #S_right = r := by
      have hdisj : Disjoint (S_left.map Function.Embedding.inl)
          (S_right.map Function.Embedding.inr) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂
        simp at h
      have hc := hS.2
      rw [hS_union, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hc
      exact hc
    have hfst_inj : Set.InjOn Prod.fst (S_right : Set (Fin (r - 3) × Fin (4 * K))) := by
      intro w₁ hw₁ w₂ hw₂ heq
      by_contra hne
      exact hS.1 (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
        (fun h ↦ hne (Sum.inr.inj h)) heq
    have hright_le : #S_right ≤ r - 3 := by
      have hle := Finset.card_image_of_injOn hfst_inj
      have himg_le : #(S_right.image Prod.fst) ≤ r - 3 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    obtain ⟨x, a, haA, hleft_eq3, hS_left_eq⟩ :=
      fwGraph_clique_core_eq hA_free hA_pos hA_lt hS (S_left := S_left)
        (fun v ↦ by simp [S_left]) (by omega)
    have hright_eq : #S_right = r - 3 := by omega
    have hfst_surj : S_right.image Prod.fst = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn hfst_inj, hright_eq]
    have hex_f : ∀ j : Fin (r - 3), ∃ b : Fin (4 * K), (j, b) ∈ S_right := fun j ↦ by
      obtain ⟨⟨_, b⟩, hjb, rfl⟩ := Finset.mem_image.mp (hfst_surj ▸ Finset.mem_univ j)
      exact ⟨b, hjb⟩
    choose f hf using hex_f
    have hS_right_eq : S_right = Finset.univ.image fun j : Fin (r - 3) ↦ (j, f j) := by
      symm
      refine Finset.eq_of_subset_of_card_le
        (fun w hw ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hf j) ?_
      rw [hright_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.mem_image]
    refine ⟨((x, ⟨a, haA⟩), f), Finset.mem_univ _, ?_⟩
    rw [hS_union, hS_left_eq, hS_right_eq]
    ext v; simp [buildClique]
  calc #((fwGraph r m K A).cliqueFinset r)
      ≤ #(Finset.univ.image buildClique) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset Params) := Finset.card_image_le
    _ = m * #A * (4 * K) ^ (r - 3) := by simp [Params, mul_assoc]

/-- Edge-disjoint packing of `m * #A` copies of `K_r` in `fwGraph r m K A` when `r * m ≤ 4 * K`:
copy `(x, a)` (`x : Fin m`, `a ∈ A`) uses the Behrend core triangle `(x, x + a, x + 2a)` together
with the booster vertex `(j, ⟨x.1 + (j.1 + 3) * a, _⟩)` in each booster part `j : Fin (r - 3)`. -/
private lemma hasEdgeDisjointCopies_fwGraph {r m K : ℕ} (hr : 3 ≤ r)
    {A : Finset ℕ} (hA_pos : ∀ a ∈ A, 0 < a) (hA_lt : ∀ a ∈ A, a < m)
    (hm_le : r * m ≤ 4 * K) :
    (⊤ : SimpleGraph (Fin r)).HasEdgeDisjointCopies (fwGraph r m K A) (m * #A) := by
  classical
  let eqIdx : Fin (m * #A) ≃ Fin m × A :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) A.equivFin.symm)
  let wVal : Fin m → A → Fin (r - 3) → Fin (4 * K) := fun x a j ↦
    ⟨x.1 + (j.1 + 3) * a.1, by
      have ha : a.1 < m := hA_lt a.1 a.2
      have hj : j.1 + 3 ≤ r - 1 := by omega
      have hmul : (j.1 + 3) * a.1 ≤ (r - 1) * m :=
        Nat.mul_le_mul hj (Nat.le_of_lt ha)
      have hsum : x.1 + (j.1 + 3) * a.1 < m + (r - 1) * m :=
        Nat.add_lt_add_of_lt_of_le x.2 hmul
      have hrm : m + (r - 1) * m = r * m := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.succ_mul, Nat.add_comm]
      exact lt_of_lt_of_le (hrm ▸ hsum) hm_le⟩
  let vOf : Fin m → A → Fin r → FWVerts r m K := fun x a i ↦
    if h0 : i.1 = 0 then Sum.inl (Sum.inl (Sum.inl x))
    else if h1 : i.1 = 1 then
      Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨x.1 + a.1, by have := hA_lt a.1 a.2; omega⟩)))
    else if h2 : i.1 = 2 then
      Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨x.1 + 2 * a.1, by have := hA_lt a.1 a.2; omega⟩)))
    else Sum.inr (⟨i.1 - 3, by have := i.2; omega⟩, wVal x a ⟨i.1 - 3, by have := i.2; omega⟩)
  have hv_adj_of : ∀ (x : Fin m) (a : A) {i j : Fin r},
      i ≠ j → (fwGraph r m K A).Adj (vOf x a i) (vOf x a j) := by
    intro x a i j hij
    have hval_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hapos : 0 < a.1 := hA_pos a.1 a.2
    have hal : a.1 < m := hA_lt a.1 a.2
    have hc01 : behrendCoreAdj A (Sum.inl x) (Sum.inr (Sum.inl ⟨x.1 + a.1, by omega⟩)) :=
      ⟨by dsimp; omega, by change x.1 + a.1 - x.1 ∈ A; rw [Nat.add_sub_cancel_left]; exact a.2⟩
    have hc02 : behrendCoreAdj A (Sum.inl x) (Sum.inr (Sum.inr ⟨x.1 + 2 * a.1, by omega⟩)) :=
      ⟨by dsimp; omega, ⟨a.1, by change x.1 + 2 * a.1 - x.1 = a.1 + a.1; omega⟩, by
        change (x.1 + 2 * a.1 - x.1) / 2 ∈ A
        rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ (by decide)]; exact a.2⟩
    have hc12 : behrendCoreAdj (m := m) A (Sum.inr (Sum.inl ⟨x.1 + a.1, by omega⟩))
        (Sum.inr (Sum.inr ⟨x.1 + 2 * a.1, by omega⟩)) :=
      ⟨by dsimp; omega, by
        change x.1 + 2 * a.1 - (x.1 + a.1) ∈ A
        rw [show x.1 + 2 * a.1 - (x.1 + a.1) = a.1 by omega]; exact a.2⟩
    dsimp only [vOf]
    split_ifs with h0i h0j h1j h2j h1i h0j' h1j' h2j' h2i h0j'' h1j'' h2j'' h0j''' h1j''' h2j'''
    · exact (hval_ne (by omega)).elim
    · exact hc01
    · exact hc02
    · trivial
    · exact behrendCoreAdj_symm A _ _ hc01
    · exact (hval_ne (by omega)).elim
    · exact hc12
    · trivial
    · exact behrendCoreAdj_symm A _ _ hc02
    · exact behrendCoreAdj_symm A _ _ hc12
    · exact (hval_ne (by omega)).elim
    · trivial
    · trivial
    · trivial
    · trivial
    · change (⟨i.1 - 3, _⟩ : Fin (r - 3)) ≠ ⟨j.1 - 3, _⟩
      intro heq; have := Fin.mk.inj heq; omega
  let φ : Fin (m * #A) → (⊤ : SimpleGraph (Fin r)).Copy (fwGraph r m K A) := fun idx ↦
    ⟨⟨vOf (eqIdx idx).1 (eqIdx idx).2, fun {i j} hij ↦ hv_adj_of _ _ hij⟩, fun i j hij ↦ by
      by_contra hne
      have hadj := hv_adj_of (eqIdx idx).1 (eqIdx idx).2 hne
      change vOf (eqIdx idx).1 (eqIdx idx).2 i = vOf (eqIdx idx).1 (eqIdx idx).2 j at hij
      rw [hij] at hadj
      exact (fwGraph r m K A).loopless.irrefl _ hadj⟩
  refine ⟨φ, fun idx₁ idx₂ hne ↦ Set.disjoint_left.mpr ?_⟩
  intro e he₁ he₂
  rw [mem_copyEdgeSet] at he₁ he₂
  obtain ⟨e₁, he₁_top, rfl⟩ := he₁
  obtain ⟨e₂, he₂_top, heq⟩ := he₂
  induction e₁ using Sym2.ind with | _ i₁ j₁ =>
  induction e₂ using Sym2.ind with | _ i₂ j₂ =>
  have hi1j1 : i₁ ≠ j₁ := he₁_top
  change s(φ idx₂ i₂, φ idx₂ j₂) = s(φ idx₁ i₁, φ idx₁ j₁) at heq
  rw [Sym2.eq_iff] at heq
  let idxOf : FWVerts r m K → ℕ
    | Sum.inl (Sum.inl (Sum.inl _)) => 0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl _))) => 1
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr _))) => 2
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr (j, _) => j.1 + 3
  let linOf : FWVerts r m K → ℕ
    | Sum.inl (Sum.inl (Sum.inl x)) => x.1
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl y))) => y.1
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr z))) => z.1
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr (_, w) => w.1
  have hproj : ∀ (x : Fin m) (a : A) (u : Fin r),
      idxOf (vOf x a u) = u.1 ∧ linOf (vOf x a u) = x.1 + u.1 * a.1 := fun x a u ↦ by
    dsimp only [vOf]; split_ifs with h0 h1 h2
    · simp [idxOf, linOf, h0]
    · simp [idxOf, linOf, h1]
    · simp [idxOf, linOf, h2]
    · dsimp only [idxOf, linOf, wVal]; exact ⟨by omega, by rw [show u.1 - 3 + 3 = u.1 by omega]⟩
  have hvertex_eq : ∀ (u₁ u₂ : Fin r), φ idx₁ u₁ = φ idx₂ u₂ →
      u₁ = u₂ ∧ ((eqIdx idx₁).1).1 + u₁.1 * ((eqIdx idx₁).2).1 =
        ((eqIdx idx₂).1).1 + u₁.1 * ((eqIdx idx₂).2).1 := fun u₁ u₂ hu_eq ↦ by
    change vOf (eqIdx idx₁).1 (eqIdx idx₁).2 u₁ = vOf (eqIdx idx₂).1 (eqIdx idx₂).2 u₂ at hu_eq
    have hu12 : u₁ = u₂ := Fin.ext (by simpa only [(hproj _ _ _).1] using congrArg idxOf hu_eq)
    subst hu12; exact ⟨rfl, by simpa only [(hproj _ _ _).2] using congrArg linOf hu_eq⟩
  have hsolve_pair : ∀ (p₁ q₁ p₂ q₂ : Fin r), p₁ ≠ q₁ →
      φ idx₁ p₁ = φ idx₂ p₂ → φ idx₁ q₁ = φ idx₂ q₂ → idx₁ = idx₂ := by
    intro p₁ q₁ p₂ q₂ hpq₁ hp hq
    obtain ⟨rfl, eq_p⟩ := hvertex_eq p₁ p₂ hp
    obtain ⟨rfl, eq_q⟩ := hvertex_eq q₁ q₂ hq
    have hpq_val : p₁.1 ≠ q₁.1 := Fin.val_ne_of_ne hpq₁
    have hlinZ : ((eqIdx idx₁).1.1 : ℤ) + (p₁.1 : ℤ) * ((eqIdx idx₁).2.1 : ℤ) =
        ((eqIdx idx₂).1.1 : ℤ) + (p₁.1 : ℤ) * ((eqIdx idx₂).2.1 : ℤ) ∧
        ((eqIdx idx₁).1.1 : ℤ) + (q₁.1 : ℤ) * ((eqIdx idx₁).2.1 : ℤ) =
        ((eqIdx idx₂).1.1 : ℤ) + (q₁.1 : ℤ) * ((eqIdx idx₂).2.1 : ℤ) :=
      ⟨by exact_mod_cast eq_p, by exact_mod_cast eq_q⟩
    have hdiff :
        ((p₁.1 : ℤ) - (q₁.1 : ℤ)) * (((eqIdx idx₁).2.1 : ℤ) - ((eqIdx idx₂).2.1 : ℤ)) = 0 := by
      linarith [hlinZ.1, hlinZ.2]
    have hpqZ_ne : (p₁.1 : ℤ) - (q₁.1 : ℤ) ≠ 0 := by omega
    have haZ_eq : ((eqIdx idx₁).2.1 : ℤ) - ((eqIdx idx₂).2.1 : ℤ) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hpqZ_ne
    have ha_eq : ((eqIdx idx₁).2).1 = ((eqIdx idx₂).2).1 := by omega
    have hx_eq : ((eqIdx idx₁).1).1 = ((eqIdx idx₂).1).1 := by rw [ha_eq] at eq_p; omega
    exact eqIdx.injective (Prod.ext (Fin.ext hx_eq) (Subtype.ext ha_eq))
  apply hne
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hsolve_pair i₁ j₁ i₂ j₂ hi1j1 h1.symm h2.symm
  · exact hsolve_pair i₁ j₁ j₂ i₂ hi1j1 h2.symm h1.symm

/-- Minimum degree lower bound in `fwGraph r m K A`: every vertex has degree at least
`(4 * r - 10) * K`. -/
private lemma four_mul_sub_ten_mul_le_degree_fwGraph {r m K : ℕ} (hr : 3 ≤ r)
    (A : Finset ℕ) (v : FWVerts r m K) [DecidableRel (fwGraph r m K A).Adj] :
    (4 * r - 10) * K ≤ (fwGraph r m K A).degree v := by
  rw [← card_neighborFinset_eq_degree]
  let embU : Fin 6 × Fin K ↪ FWVerts r m K :=
    ⟨fun u ↦ Sum.inl (Sum.inr u), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩
  let embW : Fin (r - 3) × Fin (4 * K) ↪ FWVerts r m K := Function.Embedding.inr
  have hdisj_UW : ∀ (S₁ : Finset (Fin 6 × Fin K)) (S₂ : Finset (Fin (r - 3) × Fin (4 * K))),
      Disjoint (S₁.map embU) (S₂.map embW) := fun S₁ S₂ ↦ by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂
    simp [embU, embW] at h
  rcases v with ((c | ⟨i, t⟩) | ⟨j, s⟩)
  · let S_c6 : Finset (Fin 6) :=
      match c with
      | Sum.inl _ => {0, 3}
      | Sum.inr (Sum.inl _) => {2, 5}
      | Sum.inr (Sum.inr _) => {1, 4}
    have hSc6_card : #S_c6 = 2 := by
      rcases c with _ | (_ | _) <;> (dsimp only [S_c6]; decide)
    have hSc6_adj : ∀ i' ∈ S_c6, coreToC6Adj c i' := by
      rcases c with _ | (_ | _) <;> intro i' hi' <;>
        (simp only [S_c6, Finset.mem_insert, Finset.mem_singleton] at hi'; exact hi')
    let N₁ := (S_c6 ×ˢ (Finset.univ : Finset (Fin K))).map embU
    let N₂ := (Finset.univ : Finset (Fin (r - 3) × Fin (4 * K))).map embW
    have hsub : N₁ ∪ N₂ ⊆ (fwGraph r m K A).neighborFinset (Sum.inl (Sum.inl c)) := fun x hx ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · obtain ⟨⟨i', _⟩, hu, rfl⟩ := Finset.mem_map.mp hx₁
        exact hSc6_adj i' (Finset.mem_product.mp hu).1
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₂; trivial
    have hcard : #(N₁ ∪ N₂) = 2 * K + (r - 3) * (4 * K) := by
      rw [Finset.card_union_of_disjoint (hdisj_UW _ _)]; simp [hSc6_card]
    have hge : (4 * r - 10) * K = 2 * K + (r - 3) * (4 * K) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
    exact (hge ▸ hcard) ▸ Finset.card_le_card hsub
  · let S_c6 : Finset (Fin 6) := Finset.univ.filter fun i' ↦ c6IdxAdj i i'
    have hSc6_card : #S_c6 = 2 := by revert S_c6; fin_cases i <;> decide
    let N₁ := (S_c6 ×ˢ (Finset.univ : Finset (Fin K))).map embU
    let N₂ := (Finset.univ : Finset (Fin (r - 3) × Fin (4 * K))).map embW
    have hsub : N₁ ∪ N₂ ⊆
        (fwGraph r m K A).neighborFinset (Sum.inl (Sum.inr (i, t))) := fun x hx ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · obtain ⟨⟨i', _⟩, hu, rfl⟩ := Finset.mem_map.mp hx₁
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₂; trivial
    have hcard : #(N₁ ∪ N₂) = 2 * K + (r - 3) * (4 * K) := by
      rw [Finset.card_union_of_disjoint (hdisj_UW _ _)]; simp [hSc6_card]
    have hge : (4 * r - 10) * K = 2 * K + (r - 3) * (4 * K) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
    exact (hge ▸ hcard) ▸ Finset.card_le_card hsub
  · let N₁ := (Finset.univ : Finset (Fin 6 × Fin K)).map embU
    let S_rem : Finset (Fin (r - 3)) := Finset.univ.erase j
    have hSrem_card : #S_rem = r - 4 := by
      have := j.2
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    let N₂ := (S_rem ×ˢ (Finset.univ : Finset (Fin (4 * K)))).map embW
    have hsub : N₁ ∪ N₂ ⊆ (fwGraph r m K A).neighborFinset (Sum.inr (j, s)) := fun x hx ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁; trivial
      · obtain ⟨⟨_, _⟩, hw, rfl⟩ := Finset.mem_map.mp hx₂
        exact (Finset.ne_of_mem_erase (Finset.mem_product.mp hw).1).symm
    have hcard : #(N₁ ∪ N₂) = 6 * K + (r - 4) * (4 * K) := by
      rw [Finset.card_union_of_disjoint (hdisj_UW _ _)]; simp [hSrem_card]
    have hge : (4 * r - 10) * K = 6 * K + (r - 4) * (4 * K) := by
      have := j.2; rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
    exact (hge ▸ hcard) ▸ Finset.card_le_card hsub

private lemma copyCount_top_fin_le_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} :
    G.copyCount (⊤ : SimpleGraph (Fin r)) ≤ #(G.cliqueFinset r) := by
  classical
  rw [copyCount]
  refine Finset.card_le_card_of_injOn (fun S ↦ S.verts.toFinset) ?_ ?_
  · intro S hS
    rw [Finset.mem_coe] at hS ⊢
    obtain ⟨_, ⟨f⟩⟩ := Finset.mem_filter.mp hS
    refine mem_cliqueFinset_iff.mpr ⟨fun u hu v hv hne ↦ ?_,
      by rw [Set.toFinset_card]; simpa using Fintype.card_congr f.symm.toEquiv⟩
    rw [Finset.mem_coe, Set.mem_toFinset] at hu hv
    have hne_sub : (⟨u, hu⟩ : S.verts) ≠ ⟨v, hv⟩ := fun h ↦ hne (congrArg Subtype.val h)
    have htop : (⊤ : SimpleGraph (Fin r)).Adj (f.symm ⟨u, hu⟩) (f.symm ⟨v, hv⟩) :=
      f.symm.injective.ne hne_sub
    exact S.adj_sub (by simpa using f.symm.map_rel_iff.mp htop)
  · intro S₁ hS₁ S₂ hS₂ hv_eq
    rw [Finset.mem_coe] at hS₁ hS₂
    obtain ⟨_, ⟨f₁⟩⟩ := Finset.mem_filter.mp hS₁
    obtain ⟨_, ⟨f₂⟩⟩ := Finset.mem_filter.mp hS₂
    have hverts : S₁.verts = S₂.verts := by simpa [Set.ext_iff] using Finset.ext_iff.mp hv_eq
    have hadj_imp : ∀ {A B : G.Subgraph}, ((⊤ : SimpleGraph (Fin r)) ≃g B.coe) →
        A.verts = B.verts → ∀ {v w}, A.Adj v w → B.Adj v w := by
      intro A B g hv v w hadj
      have hne : (⟨v, hv ▸ A.edge_vert hadj⟩ : B.verts) ≠ ⟨w, hv ▸ A.edge_vert hadj.symm⟩ :=
        fun h ↦ G.ne_of_adj (A.adj_sub hadj) (congrArg Subtype.val h)
      have htop : (⊤ : SimpleGraph (Fin r)).Adj (g.symm _) (g.symm _) := g.symm.injective.ne hne
      simpa using g.symm.map_rel_iff.mp htop
    ext v w
    · exact Set.ext_iff.mp hverts v
    · exact ⟨hadj_imp f₂ hverts, hadj_imp f₁ hverts.symm⟩

/-- Sub-polynomial growth of `√(log m)`: for every `C : ℝ`, some `m ≥ 4096` satisfies
`C * √(log m) < log m`. -/
private lemma exists_nat_mul_sqrt_log_lt_log (C : ℝ) :
    ∃ m : ℕ, 4096 ≤ m ∧ C * Real.sqrt (Real.log (m : ℝ)) < Real.log (m : ℝ) := by
  let B : ℝ := max (max C 1 + 1) 5
  have hB_pos : 0 < B := by positivity
  have hC_lt : C < B := lt_of_le_of_lt (le_max_left C 1)
    (lt_of_lt_of_le (lt_add_one _) (le_max_left _ 5))
  let m : ℕ := max 4096 (⌈Real.exp (B ^ 2)⌉₊ + 1)
  refine ⟨m, le_max_left _ _, ?_⟩
  have hm_gt_exp : Real.exp (B ^ 2) < (m : ℝ) := (Nat.le_ceil _).trans_lt
    (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hlog_gt : B ^ 2 < Real.log (m : ℝ) := by
    rwa [← Real.log_exp (B ^ 2),
      Real.log_lt_log_iff (Real.exp_pos _) (lt_trans (Real.exp_pos _) hm_gt_exp)]
  have hlog_pos : 0 < Real.log (m : ℝ) := lt_trans (sq_pos_of_pos hB_pos) hlog_gt
  have hsqrt_gt : B < Real.sqrt (Real.log (m : ℝ)) := by
    simpa [Real.sqrt_sq hB_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg B) hlog_gt
  have hsqrt_pos : 0 < Real.sqrt (Real.log (m : ℝ)) := lt_trans hB_pos hsqrt_gt
  exact (mul_lt_mul_of_pos_right hC_lt hsqrt_pos).trans
    ((mul_lt_mul_of_pos_right hsqrt_gt hsqrt_pos).trans_eq (Real.mul_self_sqrt hlog_pos.le))

/-- Positive shifted Behrend `3`-AP-free finset `A ⊆ {1, ..., m - 1}` satisfying Behrend's
Roth lower bound. -/
private lemma exists_behrend_ap_free_finset {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : Finset ℕ, ThreeAPFree (A : Set ℕ) ∧ (∀ a ∈ A, 0 < a) ∧ (∀ a ∈ A, a < m) ∧
      (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) ≤ 2 * (#A : ℝ) ∧ 0 < #A := by
  let m' : ℕ := m - 1
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_free⟩ := rothNumberNat_spec m'
  let A : Finset ℕ := A₀.map (addRightEmbedding 1)
  have hA_card : #A = rothNumberNat m' := by rw [Finset.card_map, hA₀_card]
  have hA_free : ThreeAPFree (A : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ a₃ ha₃ hsum
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp ha₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp ha₂
    obtain ⟨x₃, hx₃, rfl⟩ := Finset.mem_map.mp ha₃
    change (x₁ + 1) + (x₃ + 1) = (x₂ + 1) + (x₂ + 1) at hsum
    exact congrArg (· + 1) (hA₀_free hx₁ hx₂ hx₃ (by omega))
  have hA_pos : ∀ a ∈ A, 0 < a := fun a ha ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha; change 0 < x + 1; omega
  have hA_lt : ∀ a ∈ A, a < m := fun a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    have hx_lt : x < m' := Finset.mem_range.mp (hA₀_sub hx)
    change x + 1 < m; omega
  have hBehrend_m : (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) ≤ 2 * (#A : ℝ) := by
    have hsub_add : rothNumberNat m ≤ rothNumberNat m' + 1 := by
      calc rothNumberNat m = rothNumberNat (m' + 1) := by rw [show m = m' + 1 by omega]
        _ ≤ rothNumberNat m' + rothNumberNat 1 := rothNumberNat_add_le m' 1
        _ ≤ rothNumberNat m' + 1 := Nat.add_le_add_left (rothNumberNat_le 1) _
    have hA_pos_nat : 1 ≤ rothNumberNat m' := by
      have h1 : rothNumberNat 1 ≤ rothNumberNat m' := rothNumberNat.mono (by omega : 1 ≤ m')
      have hr1 : 1 ≤ rothNumberNat 1 := by
        rw [rothNumberNat_def]
        have hsub0 : ({0} : Finset ℕ) ⊆ Finset.range 1 := by decide
        have hfree0 : ThreeAPFree (({0} : Finset ℕ) : Set ℕ) := by simp
        exact (Finset.card_singleton 0).symm.trans_le (hfree0.le_addRothNumber hsub0)
      omega
    have h2A : (rothNumberNat m : ℝ) ≤ 2 * (#A : ℝ) := by
      rw [hA_card]; exact_mod_cast (by omega : rothNumberNat m ≤ 2 * rothNumberNat m')
    exact (Behrend.roth_lower_bound (N := m)).trans h2A
  have hA_nonempty : 0 < #A := by
    have hposR : (0 : ℝ) < 2 * (#A : ℝ) :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)) hBehrend_m
    have hposA : (0 : ℝ) < (#A : ℝ) := by linarith
    exact Nat.cast_pos.mp hposA
  exact ⟨A, hA_free, hA_pos, hA_lt, hBehrend_m, hA_nonempty⟩

/-- Minimum-degree check for the `Fin N`-indexed copy of `fwGraph r m (s * m) A`. -/
private lemma fwGraph_minDegree_ge {r m s N : ℕ} (hr : 3 ≤ r) (hm_pos : 0 < m)
    {A : Finset ℕ} {γ : ℝ} (hγ : γ < (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3))
    (hs_ge : (6 : ℝ) ≤ (4 * (r : ℝ) - 6) *
      ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) - γ) * (s : ℝ))
    (hN_eq : N = 6 * m + (4 * r - 6) * (s * m))
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hiso : fwGraph r m (s * m) A ≃g G) :
    γ * (N : ℝ) ≤ (G.minDegree : ℝ) := by
  classical
  have h2r3_pos : (0 : ℝ) < 2 * (r : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  let η : ℝ := (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) - γ
  have hη_pos : 0 < η := sub_pos.mpr hγ
  have hN_pos : 0 < N := by
    rw [hN_eq]; exact Nat.add_pos_left (Nat.mul_pos (by decide) hm_pos) _
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  obtain ⟨v_min, hv_min⟩ := G.exists_minimal_degree_vertex
  rw [hv_min, ← hiso.symm.degree_eq v_min]
  refine le_trans ?_ (Nat.cast_le.mpr
    (four_mul_sub_ten_mul_le_degree_fwGraph hr A (hiso.symm v_min)))
  have h4r10R : (((4 * r - 10) * (s * m) : ℕ) : ℝ) = (4 * (r : ℝ) - 10) * ((s * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 10 ≤ 4 * r)]; push_cast; ring
  have hNR' : (N : ℝ) = 6 * (m : ℝ) + (4 * (r : ℝ) - 6) * ((s * m : ℕ) : ℝ) := by
    rw [hN_eq]; push_cast [Nat.cast_sub (by omega : 6 ≤ 4 * r)]; ring
  rw [h4r10R, hNR']
  have hγ_eq : γ = (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) - η := by dsimp only [η]; ring
  have hratio : ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3)) * (4 * (r : ℝ) - 6) =
      4 * (r : ℝ) - 10 := by
    field_simp [h2r3_pos.ne']; ring
  have h6m_le : 6 * (m : ℝ) ≤ (4 * (r : ℝ) - 6) * η * ((s * m : ℕ) : ℝ) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hs_ge (Nat.cast_nonneg m)).trans_eq (by ring)
  have hγ_le_one : γ ≤ 1 := by
    have : (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) < 1 := (div_lt_one h2r3_pos).mpr (by linarith)
    linarith
  calc γ * (6 * (m : ℝ) + (4 * (r : ℝ) - 6) * ((s * m : ℕ) : ℝ))
      = γ * (6 * (m : ℝ)) + (4 * (r : ℝ) - 10) * ((s * m : ℕ) : ℝ) -
          (4 * (r : ℝ) - 6) * η * ((s * m : ℕ) : ℝ) := by
        rw [hγ_eq, ← hratio]; ring
    _ ≤ 1 * (6 * (m : ℝ)) + (4 * (r : ℝ) - 10) * ((s * m : ℕ) : ℝ) -
          (4 * (r : ℝ) - 6) * η * ((s * m : ℕ) : ℝ) := by gcongr
    _ ≤ (4 * (r : ℝ) - 10) * ((s * m : ℕ) : ℝ) := by linarith

/-- Behrend asymptotic contradiction: for `m ≥ 4096` with `C_const * √(log m) < log m`, no
polynomial supersaturation constant `μ > 0` can match the `K_r`-copy upper bound on `G`. -/
private lemma absurd_polyRemoval_behrend_ineq {r m k_pack N : ℕ} (hr : 3 ≤ r)
    (hm_4096 : 4096 ≤ m) {μ D ε_m : ℝ} (hμ_pos : 0 < μ) (hD_gt1 : 1 < D)
    (hNR_eq : (N : ℝ) = D * (m : ℝ)) (hε_m_def : ε_m = (k_pack : ℝ) / (N : ℝ) ^ 2)
    (hε_m_le_one : ε_m ≤ 1)
    (hBehrend : (m : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) / 2 ≤ (k_pack : ℝ))
    (hcopy_lower : (μ * ε_m ^ (1 / μ)) * (N : ℝ) ^ r ≤ (k_pack : ℝ) * (N : ℝ) ^ (r - 3))
    (hm_log : (4 * (1 / μ + 1) + |Real.log ((2 * D ^ 2) ^ (1 / μ) / μ)| + 1) *
      Real.sqrt (Real.log (m : ℝ)) < Real.log (m : ℝ)) : False := by
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hD_pos : 0 < D := by linarith
  have hN_posR : (0 : ℝ) < (N : ℝ) := hNR_eq ▸ mul_pos hD_pos hm_posR
  have hcomb : (μ * ε_m ^ (1 / μ)) * (N : ℝ) ^ 3 ≤ (k_pack : ℝ) := by
    have h1 : ((μ * ε_m ^ (1 / μ)) * (N : ℝ) ^ 3) * (N : ℝ) ^ (r - 3) ≤
        (k_pack : ℝ) * (N : ℝ) ^ (r - 3) := by
      rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    exact le_of_mul_le_mul_right h1 (pow_pos hN_posR (r - 3))
  have hk_le_N2 : (k_pack : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hk_eq : (k_pack : ℝ) = ε_m * (N : ℝ) ^ 2 := by
      rw [hε_m_def, div_mul_cancel₀ _ (pow_pos hN_posR 2).ne']
    exact hk_eq ▸ mul_le_of_le_one_left (sq_nonneg _) hε_m_le_one
  have hμ_N_le_one : μ * ε_m ^ (1 / μ) * (N : ℝ) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hN_posR 2)
    simpa [mul_assoc, ← pow_succ'] using hcomb.trans hk_le_N2
  have hε_m_nn : 0 ≤ ε_m := hε_m_def ▸ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hμ_m_le_one : μ * ε_m ^ (1 / μ) * (m : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hNR_eq ▸ le_mul_of_one_le_left hm_posR.le hD_gt1.le)
      (by positivity)).trans hμ_N_le_one
  have hε_m_ge : Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) / (2 * D ^ 2) ≤ ε_m := by
    rw [hε_m_def, hNR_eq]
    calc Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) / (2 * D ^ 2)
        = ((m : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) / 2) /
            (D * (m : ℝ)) ^ 2 := by field_simp [hm_posR.ne', hD_pos.ne']
      _ ≤ (k_pack : ℝ) / (D * (m : ℝ)) ^ 2 := div_le_div_of_nonneg_right hBehrend (sq_nonneg _)
  have h2D2_pos : 0 < 2 * D ^ 2 := by positivity
  have hrpow_ge :
      Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) / (2 * D ^ 2) ^ (1 / μ) ≤
        ε_m ^ (1 / μ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hε_m_ge (one_div_pos.mpr hμ_pos).le
    rwa [Real.div_rpow (Real.exp_pos _).le h2D2_pos.le, ← Real.exp_mul,
      show (-4 * Real.sqrt (Real.log (m : ℝ))) * (1 / μ) =
        -4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ)) by ring] at h1
  have hexp_le :
      Real.exp (Real.log (m : ℝ) - 4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) ≤
        (2 * D ^ 2) ^ (1 / μ) / μ := by
    have hexp_eq : Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) * (m : ℝ) =
        Real.exp (Real.log (m : ℝ) - 4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) := by
      calc Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) * (m : ℝ)
          = Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) *
              Real.exp (Real.log (m : ℝ)) := by rw [Real.exp_log hm_posR]
        _ = Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ)) + Real.log (m : ℝ)) :=
            (Real.exp_add _ _).symm
        _ = Real.exp (Real.log (m : ℝ) - 4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) := by
            congr 1; ring
    have hprod : (μ / (2 * D ^ 2) ^ (1 / μ)) *
        Real.exp (Real.log (m : ℝ) - 4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) ≤ 1 := by
      rw [← hexp_eq, ← mul_assoc]
      calc (μ / (2 * D ^ 2) ^ (1 / μ)) *
            Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) * (m : ℝ)
          = μ * (Real.exp (-4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ))) /
              (2 * D ^ 2) ^ (1 / μ)) * (m : ℝ) := by ring
        _ ≤ μ * ε_m ^ (1 / μ) * (m : ℝ) := by gcongr
        _ ≤ 1 := hμ_m_le_one
    simpa [one_div_div] using
      (le_div_iff₀' (div_pos hμ_pos (Real.rpow_pos_of_pos h2D2_pos _))).mpr hprod
  have hlog_le : Real.log (m : ℝ) - 4 * (1 / μ) * Real.sqrt (Real.log (m : ℝ)) ≤
      Real.log ((2 * D ^ 2) ^ (1 / μ) / μ) := by
    rwa [← Real.log_le_log_iff (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos h2D2_pos _) hμ_pos),
      Real.log_exp] at hexp_le
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (m : ℝ)) := by
    rw [Real.le_sqrt' zero_lt_one, one_pow]
    have hm4 : (4096 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_4096
    have hexp1_le : Real.exp 1 ≤ 3 := by
      have h := Real.exp_bound (x := 1) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h; norm_num [Finset.sum_range_succ] at h; linarith
    exact ((Real.lt_log_iff_exp_lt hm_posR).mpr (by linarith)).le
  have habs_le : Real.log ((2 * D ^ 2) ^ (1 / μ) / μ) ≤
      |Real.log ((2 * D ^ 2) ^ (1 / μ) / μ)| * Real.sqrt (Real.log (m : ℝ)) :=
    (le_abs_self _).trans (by simpa using mul_le_mul_of_nonneg_left hsqrt_ge1 (abs_nonneg _))
  have hC_ge : (4 * (1 / μ) + |Real.log ((2 * D ^ 2) ^ (1 / μ) / μ)|) *
      Real.sqrt (Real.log (m : ℝ)) <
      (4 * (1 / μ + 1) + |Real.log ((2 * D ^ 2) ^ (1 / μ) / μ)| + 1) *
        Real.sqrt (Real.log (m : ℝ)) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

/-- No `γ < (2r - 5) / (2r - 3)` is polynomial-removal admissible for `K_r`
(`⊤ : SimpleGraph (Fin r)`) when `r ≥ 3`. -/
public theorem not_isPolyRemovalAdmissible_top_fin_of_lt {r : ℕ} (hr : 3 ≤ r) {γ : ℝ}
    (hγ : γ < (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3)) :
    ¬ (⊤ : SimpleGraph (Fin r)).IsPolyRemovalAdmissible γ := by
  classical
  rw [isPolyRemovalAdmissible_iff]
  rintro ⟨_, μ, hμ_pos, hpoly⟩
  have h2r3_pos : (0 : ℝ) < 2 * (r : ℝ) - 3 := by
    have hrR : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  let η : ℝ := (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) - γ
  have hη_pos : 0 < η := sub_pos.mpr hγ
  have h4r6_pos : (0 : ℝ) < 4 * (r : ℝ) - 6 := by linarith
  let s : ℕ := max (⌈(6 : ℝ) / ((4 * (r : ℝ) - 6) * η)⌉₊ + 1) r
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  let D : ℝ := 6 + (4 * (r : ℝ) - 6) * (s : ℝ)
  have hD_gt1 : 1 < D := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs_pos
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    nlinarith
  let C_const : ℝ := 4 * (1 / μ + 1) + |Real.log ((2 * D ^ 2) ^ (1 / μ) / μ)| + 1
  obtain ⟨m, hm_4096, hm_log⟩ := exists_nat_mul_sqrt_log_lt_log C_const
  have hm_pos : 0 < m := by omega
  obtain ⟨A, hA_free, hA_pos, hA_lt, hBehrend_m, hA_nonempty⟩ :=
    exists_behrend_ap_free_finset (by omega : 2 ≤ m)
  let K : ℕ := s * m
  have hrm_le_4K : r * m ≤ 4 * K := by
    have hr_le_4s : r ≤ 4 * s := by
      have := le_max_right (⌈(6 : ℝ) / ((4 * (r : ℝ) - 6) * η)⌉₊ + 1) r; omega
    calc r * m ≤ (4 * s) * m := Nat.mul_le_mul_right m hr_le_4s
      _ = 4 * K := Nat.mul_assoc 4 s m
  let N : ℕ := Fintype.card (FWVerts r m K)
  have hN_eq : N = 6 * m + (4 * r - 6) * K := by
    have hcard_core : Fintype.card (BehrendCore m) = 6 * m := by
      simp only [BehrendCore, Fintype.card_sum, Fintype.card_fin]; omega
    have hcard_all : N = 6 * m + 6 * K + (r - 3) * (4 * K) := by
      simp only [N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard_core]
    have h4r6 : 6 ≤ 4 * r := by omega
    rw [hcard_all]; zify [hr, h4r6]; ring
  have hN_pos : 0 < N := by
    rw [hN_eq]; exact Nat.add_pos_left (Nat.mul_pos (by decide) hm_pos) _
  have hNR_eq : (N : ℝ) = D * (m : ℝ) := by
    have hr6 : 6 ≤ 4 * r := by omega
    rw [hN_eq]; dsimp only [K, D]; push_cast [Nat.cast_sub hr6]; ring
  let eqV : FWVerts r m K ≃ Fin N := Fintype.equivFin (FWVerts r m K)
  let G₀ : SimpleGraph (FWVerts r m K) := fwGraph r m K A
  let G : SimpleGraph (Fin N) := G₀.comap eqV.symm
  let hiso : G₀ ≃g G :=
    { toEquiv := eqV
      map_rel_iff' := fun {a b} ↦ by
        change G₀.Adj (eqV.symm (eqV a)) (eqV.symm (eqV b)) ↔ _; simp }
  have hs_ge : (6 : ℝ) ≤ (4 * (r : ℝ) - 6) * η * (s : ℝ) := by
    have hceil : (6 : ℝ) / ((4 * (r : ℝ) - 6) * η) ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_left _ _)))
    linarith [(div_le_iff₀ (mul_pos h4r6_pos hη_pos)).mp hceil]
  have hdeg_G : γ * (N : ℝ) ≤ (G.minDegree : ℝ) :=
    fwGraph_minDegree_ge hr hm_pos hγ hs_ge hN_eq hiso
  let k_pack : ℕ := m * #A
  let ε_m : ℝ := (k_pack : ℝ) / (N : ℝ) ^ 2
  have hε_m_pos : 0 < ε_m := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hm_pos hA_nonempty))
    (pow_pos (Nat.cast_pos.mpr hN_pos) 2)
  have hpack_G : (⊤ : SimpleGraph (Fin r)).HasEdgeDisjointCopies G k_pack := by
    obtain ⟨f₀, hf₀⟩ := hasEdgeDisjointCopies_fwGraph hr hA_pos hA_lt hrm_le_4K
    refine ⟨fun i ↦ hiso.toCopy.comp (f₀ i), fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨e₁, he₁_in, rfl⟩ ⟨e₂, he₂_in, heq⟩
    have heq₀ : Sym2.map (f₀ j) e₂ = Sym2.map (f₀ i) e₁ := by
      apply Sym2.map.injective hiso.injective
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ => exact heq
    exact Set.disjoint_left.mp (hf₀ hij) ⟨e₁, he₁_in, rfl⟩ ⟨e₂, he₂_in, heq₀⟩
  have hε_m_le_one : ε_m ≤ 1 := by
    have hE_pos : 1 ≤ ((⊤ : SimpleGraph (Fin r)).edgeFinset).card :=
      Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    have hk_le_G : k_pack ≤ G.edgeFinset.card :=
      (le_mul_of_one_le_right (Nat.zero_le _) hE_pos).trans hpack_G.mul_card_edgeFinset_le
    have hG_le_N2 : G.edgeFinset.card ≤ N ^ 2 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at h1
      exact h1.trans (by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1)))
    rw [div_le_one (pow_pos (Nat.cast_pos.mpr hN_pos) 2)]
    exact_mod_cast hk_le_G.trans hG_le_N2
  have hcopy_lower :
      (μ * ε_m ^ (1 / μ)) * (N : ℝ) ^ r ≤ (k_pack : ℝ) * (N : ℝ) ^ (r - 3) := by
    have his_delta := ((⊤ : SimpleGraph (Fin r)).isGreatest_isRemovalDelta ε_m γ).1
    have hpack_wit : ∃ k : ℕ, ε_m * (N : ℝ) ^ 2 ≤ (k : ℝ) ∧
        (⊤ : SimpleGraph (Fin r)).HasEdgeDisjointCopies G k :=
      ⟨k_pack, by
        dsimp only [ε_m]
        rw [div_mul_cancel₀ _ (pow_pos (Nat.cast_pos.mpr hN_pos) 2).ne'], hpack_G⟩
    have h1 := his_delta.2.2 N G hdeg_G hpack_wit
    simp only [Fintype.card_fin] at h1
    have hlow := (mul_le_mul_of_nonneg_right (hpoly ε_m hε_m_pos hε_m_le_one)
      (by positivity)).trans h1
    have h4K_le_N : 4 * K ≤ N := by
      rw [hN_eq]
      exact (Nat.mul_le_mul_right K (by omega : 4 ≤ 4 * r - 6)).trans (Nat.le_add_left _ _)
    have hcliq_iso : #(G.cliqueFinset r) ≤ #(G₀.cliqueFinset r) := by
      refine Finset.card_le_card_of_injOn (fun S ↦ S.map hiso.symm.toEquiv.toEmbedding) ?_
        fun _ _ _ _ h ↦ Finset.map_injective _ h
      intro S hS
      rw [Finset.mem_coe, mem_cliqueFinset_iff] at hS ⊢
      refine ⟨fun a ha b hb hne ↦ ?_, by rw [Finset.card_map, hS.2]⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
      exact hiso.symm.map_rel_iff.mpr (hS.1 hu hv (fun h ↦ hne (congrArg _ h)))
    have hupp : (G.copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤ (k_pack : ℝ) * (N : ℝ) ^ (r - 3) := by
      exact_mod_cast (copyCount_top_fin_le_card_cliqueFinset G).trans <| hcliq_iso.trans <|
        (card_cliqueFinset_fwGraph_le hr hA_free hA_pos hA_lt).trans
          (Nat.mul_le_mul_left k_pack (Nat.pow_le_pow_left h4K_le_N (r - 3)))
    exact hlow.trans hupp
  have hBehrend_sq : (m : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) / 2 ≤
      (k_pack : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hBehrend_m (Nat.cast_nonneg m)
    have h2 : (k_pack : ℝ) = (m : ℝ) * (#A : ℝ) := by dsimp only [k_pack]; push_cast; rfl
    rw [h2]; linarith
  exact absurd_polyRemoval_behrend_ineq hr hm_4096 hμ_pos hD_gt1 hNR_eq rfl hε_m_le_one
    hBehrend_sq hcopy_lower hm_log

/-- Lower bound `(2r - 5) / (2r - 3) ≤ δ_{poly-rem}(K_r)` for all `r ≥ 3`. -/
public theorem le_polyRemovalThreshold_top_fin {r : ℕ} (hr : 3 ≤ r) :
    (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) ≤ (⊤ : SimpleGraph (Fin r)).polyRemovalThreshold := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  refine le_csInf ⟨1, (⊤ : SimpleGraph (Fin r)).isPolyRemovalAdmissible_one⟩ fun γ hγ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact not_isPolyRemovalAdmissible_top_fin_of_lt hr hlt hγ

end LowerBound

end SimpleGraph
