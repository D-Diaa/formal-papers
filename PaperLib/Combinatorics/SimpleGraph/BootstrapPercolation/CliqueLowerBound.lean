module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.Positivity

/-!
# Quadratic $K_6$-Bootstrap Lower Bound Staying $K_7$-Free

This module constructs a $K_6$-bootstrap percolation process on $n$-vertex graphs whose running
time is at least $n^2 / 2000$ while every iterate remains $K_7$-free.

1. **Triangle-necklace hypergraph construction**: For $k \ge 2$, set $p := 3k$, $q := 3(k + 1)$,
   and $L := 3k(k + 1) - 1$. On the $(12k + 6)$-vertex partition
   $V_k := (\mathrm{Fin}\,p \oplus \mathrm{Fin}\,p) \oplus (\mathrm{Fin}\,q \oplus \mathrm{Fin}\,q)$
   each side hosts a cyclic triangle necklace of $p$ or $q$ triangles, and the $r$-th $6$-uniform
   hyperedge ($r < L$) pairs triangle $r \bmod p$ on the left with triangle $r \bmod q$ on the
   right. Its $2$-skeleton $G^*$ is $K_7$-free and rigid: every embedded $K_6 - e$ in $G^*$ has
   vertex set equal to some hyperedge $h_r$.
2. **Exact linear-step percolation**: Deleting one cross-edge $e_s$ from $h_s \cap h_{s+1}$ for each
   $s < L$ produces a starting graph $G_0 \le G^*$ whose $t$-th $K_6$-bootstrap iterate restores
   precisely $\{e_0, \dots, e_{t-1}\}$ for $0 \le t \le L$ and stabilizes at $G^*$ in exact time
   $L = 3k(k + 1) - 1$, staying $K_7$-free throughout.
3. **All vertex counts, asymptotics, sharpness, and concrete witness**: Padding with isolated
   vertices ($\delta(K_6) = 5 \ge 2$) extends the bound to all $n \ge 6$ over $\mathbb{R}$ and all
   $n \in \mathbb{N}$ under natural floor division, giving $n^2 = O(M_{K_6}(n))$, together with
   sharpness for $1 \le n < 6$ and an explicit $30$-vertex witness of running time $17$.

## Main declarations

- `SimpleGraph.exists_k6_bootstrap_quadratic_k7_free`
- `SimpleGraph.exists_k6_bootstrap_nat_quadratic_k7_free`
- `SimpleGraph.isBigO_sq_maxBootstrapTime_k6`
- `SimpleGraph.not_exists_k6_bootstrap_real_quadratic_of_lt_six`
- `SimpleGraph.exists_nontrivial_k6_bootstrap_k7_free_witness`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cyclic Successor and Single-Side Triangle Necklace -/

section TriangleNecklace

private def nextFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

private lemma nextFin_val_eq {m : ℕ} (i : Fin m) :
    (nextFin i).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
  change (i.1 + 1) % m = _; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hm : i.1 + 1 = m := by omega
    simp [hm]

private lemma nextFin_injective {m : ℕ} : Function.Injective (@nextFin m) := by
  intro i j hij; have hval := congrArg Fin.val hij
  simp only [nextFin_val_eq] at hval; apply Fin.ext; split_ifs at hval <;> omega

private lemma nextFin_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : nextFin i ≠ i := by
  intro h; have h := congrArg Fin.val h; simp only [nextFin_val_eq] at h; split_ifs at h <;> omega

private lemma nextFin_iter2_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    nextFin (nextFin i) ≠ i := by
  intro h; have h := congrArg Fin.val h; simp only [nextFin_val_eq] at h; split_ifs at h <;> omega

private lemma nextFin_iter3_ne_self {m : ℕ} (hm : 4 ≤ m) (i : Fin m) :
    nextFin (nextFin (nextFin i)) ≠ i := by
  intro h; have h := congrArg Fin.val h; simp only [nextFin_val_eq] at h; split_ifs at h <;> omega

private lemma nextFin_mod_three {m : ℕ} (hm3 : 3 ∣ m) (i : Fin m) :
    (nextFin i).1 % 3 = (i.1 + 1) % 3 := Nat.mod_mod_of_dvd (i.1 + 1) hm3

private def neckTri {m : ℕ} (i : Fin m) : Set (Fin m ⊕ Fin m) :=
  {Sum.inl i, Sum.inl (nextFin i), Sum.inr i}

private lemma mem_neckTri_iff {m : ℕ} {i : Fin m} {u : Fin m ⊕ Fin m} :
    u ∈ neckTri i ↔ u = Sum.inl i ∨ u = Sum.inl (nextFin i) ∨ u = Sum.inr i := by simp [neckTri]

private lemma inl_mem_neckTri_iff {m : ℕ} {i a : Fin m} :
    Sum.inl a ∈ neckTri i ↔ a = i ∨ a = nextFin i := by simp [neckTri]

private lemma inr_mem_neckTri_iff {m : ℕ} {i a : Fin m} :
    Sum.inr a ∈ neckTri i ↔ a = i := by simp [neckTri]

private lemma neckTri_card_le {m : ℕ} (i : Fin m) :
    ({Sum.inl i, Sum.inl (nextFin i), Sum.inr i} : Finset (Fin m ⊕ Fin m)).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (by simp)) 1)

private lemma neckTri_eq_of_three_mem {m : ℕ} {i : Fin m} {u₁ u₂ u₃ : Fin m ⊕ Fin m}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu1 : u₁ ∈ neckTri i) (hu2 : u₂ ∈ neckTri i) (hu3 : u₃ ∈ neckTri i) :
    ({u₁, u₂, u₃} : Set (Fin m ⊕ Fin m)) = neckTri i := by
  let s : Finset (Fin m ⊕ Fin m) := {u₁, u₂, u₃}
  let t : Finset (Fin m ⊕ Fin m) := {Sum.inl i, Sum.inl (nextFin i), Sum.inr i}
  have hscard : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
  have hst : s ⊆ t := fun u hu ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simpa [t, mem_neckTri_iff]
  have heq : s = t := Finset.eq_of_subset_of_card_le hst (by simpa [hscard] using neckTri_card_le i)
  ext u; simpa [s, t, mem_neckTri_iff] using Finset.ext_iff.mp heq u

private lemma not_four_mem_neckTri {m : ℕ} {i : Fin m} {f : Fin 4 ↪ Fin m ⊕ Fin m}
    (hf : ∀ x : Fin 4, f x ∈ neckTri i) : False := by
  let t : Finset (Fin m ⊕ Fin m) := {Sum.inl i, Sum.inl (nextFin i), Sum.inr i}
  have hsub : Finset.univ.image f ⊆ t := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, -, rfl⟩; simpa [t, mem_neckTri_iff] using hf x
  have hcard : 4 ≤ t.card := by
    simpa [Finset.card_image_of_injective _ f.injective] using Finset.card_le_card hsub
  have hle : t.card ≤ 3 := neckTri_card_le i; omega

private def triangleNecklace (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := u ≠ v ∧ ∃ i : Fin m, u ∈ neckTri i ∧ v ∈ neckTri i
  symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma triangleNecklace_adj_inr_left {m : ℕ} {i : Fin m} {v : Fin m ⊕ Fin m}
    (hadj : (triangleNecklace m).Adj (Sum.inr i) v) : v ∈ neckTri i := by
  rcases hadj with ⟨-, t, ht, hv⟩; rw [inr_mem_neckTri_iff] at ht; rwa [ht]

private lemma triangleNecklace_adj_inl_inl {m : ℕ} {a b : Fin m}
    (hadj : (triangleNecklace m).Adj (Sum.inl a) (Sum.inl b)) :
    b = nextFin a ∨ a = nextFin b := by
  rcases hadj with ⟨hne, t, ha, hb⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inl h)
  rw [inl_mem_neckTri_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, .inl rfl, .inr rfl, absurd rfl hab]

private lemma neckTri_inter_eq_of_ne {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (hij : i ≠ j)
    {u v : Fin m ⊕ Fin m} (hui : u ∈ neckTri i) (hvi : v ∈ neckTri i)
    (huj : u ∈ neckTri j) (hvj : v ∈ neckTri j) : u = v := by
  by_contra hne
  have hpair : ∀ {a b : Fin m}, a ≠ b → Sum.inl a ∈ neckTri b → Sum.inl (nextFin a) ∈ neckTri b →
      False := fun hab h1 h2 ↦ by
    rw [inl_mem_neckTri_iff] at h1 h2
    rcases h1 with h | rfl
    · exact hab h
    · rcases h2 with h | h
      exacts [nextFin_iter2_ne_self hm _ h, nextFin_ne_self (by omega) _ (nextFin_injective h)]
  rw [mem_neckTri_iff] at hui hvi
  rcases hui with rfl | rfl | rfl
  · rcases hvi with h | rfl | rfl
    exacts [hne h.symm, hpair hij huj hvj, hij (inr_mem_neckTri_iff.mp hvj)]
  · rcases hvi with rfl | h | rfl
    exacts [hpair hij hvj huj, hne h.symm, hij (inr_mem_neckTri_iff.mp hvj)]
  · exact hij (inr_mem_neckTri_iff.mp huj)

private lemma triangleNecklace_triangle {m : ℕ} (hm : 4 ≤ m) {u v w : Fin m ⊕ Fin m}
    (huv : (triangleNecklace m).Adj u v) (huw : (triangleNecklace m).Adj u w)
    (hvw : (triangleNecklace m).Adj v w) :
    ∃ i : Fin m, u ∈ neckTri i ∧ v ∈ neckTri i ∧ w ∈ neckTri i := by
  cases u with
  | inr i =>
    exact ⟨i, by simp [neckTri], triangleNecklace_adj_inr_left huv,
      triangleNecklace_adj_inr_left huw⟩
  | inl a =>
    cases v with
    | inr i =>
      exact ⟨i, triangleNecklace_adj_inr_left huv.symm, by simp [neckTri],
        triangleNecklace_adj_inr_left hvw⟩
    | inl b =>
      cases w with
      | inr i =>
        exact ⟨i, triangleNecklace_adj_inr_left huw.symm,
          triangleNecklace_adj_inr_left hvw.symm, by simp [neckTri]⟩
      | inl c =>
        exfalso
        have hab : a ≠ b := fun h ↦ huv.1 (congrArg Sum.inl h)
        have hac : a ≠ c := fun h ↦ huw.1 (congrArg Sum.inl h)
        have hbc : b ≠ c := fun h ↦ hvw.1 (congrArg Sum.inl h)
        rcases triangleNecklace_adj_inl_inl huv with rfl | rfl
        · rcases triangleNecklace_adj_inl_inl hvw with rfl | h1
          · rcases triangleNecklace_adj_inl_inl huw with h2 | h2
            exacts [hab (nextFin_injective h2.symm), nextFin_iter3_ne_self hm a h2.symm]
          · exact hac (nextFin_injective h1)
        · rcases triangleNecklace_adj_inl_inl hvw with h1 | rfl
          · exact hac h1.symm
          · rcases triangleNecklace_adj_inl_inl huw with h2 | h2
            exacts [nextFin_iter3_ne_self hm c h2.symm, hbc (nextFin_injective h2)]

private lemma triangleNecklace_diamond_free {m : ℕ} (hm : 4 ≤ m) {f : Fin 4 ↪ Fin m ⊕ Fin m}
    {a b : Fin 4}
    (hf : ∀ ⦃x y : Fin 4⦄, x ≠ y → s(x, y) ≠ s(a, b) → (triangleNecklace m).Adj (f x) (f y)) :
    False := by
  have hex : ∃ p q c d : Fin 4,
      p ≠ q ∧ c ≠ d ∧ c ≠ p ∧ c ≠ q ∧ d ≠ p ∧ d ≠ q ∧
      s(c, d) ≠ s(a, b) ∧ s(c, p) ≠ s(a, b) ∧ s(d, p) ≠ s(a, b) ∧
      s(c, q) ≠ s(a, b) ∧ s(d, q) ≠ s(a, b) := by fin_cases a <;> fin_cases b <;> decide
  rcases hex with ⟨p, q, c, d, hpq, hcd, hcp, hcq, hdp, hdq, hscd, hscp, hsdp, hscq, hsdq⟩
  obtain ⟨i, hci, hdi, hpi⟩ :=
    triangleNecklace_triangle hm (hf hcd hscd) (hf hcp hscp) (hf hdp hsdp)
  obtain ⟨j, hcj, hdj, hqj⟩ :=
    triangleNecklace_triangle hm (hf hcd hscd) (hf hcq hscq) (hf hdq hsdq)
  have hij : i = j := by
    by_contra hne
    exact hcd (f.injective (neckTri_inter_eq_of_ne (by omega) hne hci hdi hcj hdj))
  subst hij
  have huniv : ({p, q, c, d} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, Fintype.card_fin]
    · simpa using hcd
    · simp [hcq.symm, hdq.symm]
    · simp [hpq, hcp.symm, hdp.symm]
  refine not_four_mem_neckTri (i := i) (f := f) fun x ↦ ?_
  have hx : x ∈ ({p, q, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl; exacts [hpi, hqj, hci, hdi]

private lemma neckTri_mem_inter {m : ℕ} {i t : Fin m} {u : Fin m ⊕ Fin m}
    (hi : u ∈ neckTri i) (ht : u ∈ neckTri t) : t = i ∨ nextFin t = i ∨ t = nextFin i := by
  rw [mem_neckTri_iff] at hi
  rcases hi with rfl | rfl | rfl
  · rw [inl_mem_neckTri_iff] at ht
    rcases ht with h | h; exacts [.inl h.symm, .inr (.inl h.symm)]
  · rw [inl_mem_neckTri_iff] at ht
    rcases ht with h | h; exacts [.inr (.inr h.symm), .inl (nextFin_injective h.symm)]
  · rw [inr_mem_neckTri_iff] at ht; exact .inl ht.symm

private lemma triangleNecklace_mod_three_sep {m : ℕ} (hm3 : 3 ∣ m) {i j : Fin m}
    (hij : i.1 % 3 = j.1 % 3) {u v : Fin m ⊕ Fin m}
    (hu : u ∈ neckTri i) (hv : v ∈ neckTri j)
    (hadj : (triangleNecklace m).Adj u v) : i = j := by
  rcases hadj with ⟨-, t, hut, hvt⟩
  have hmod : ∀ {a b : Fin m}, nextFin a = b → (a.1 + 1) % 3 = b.1 % 3 := fun h ↦ by
    rw [← h, nextFin_mod_three hm3]
  rcases neckTri_mem_inter hu hut with rfl | hti | hti <;>
    rcases neckTri_mem_inter hv hvt with rfl | htj | htj
  · rfl
  · have := hmod htj; omega
  · have := hmod htj.symm; omega
  · have := hmod hti; omega
  · exact hti.symm.trans htj
  · have := hmod hti; have := hmod htj.symm; omega
  · have := hmod hti.symm; omega
  · have := hmod hti.symm; have := hmod htj; omega
  · exact nextFin_injective (hti.symm.trans htj)

end TriangleNecklace

/-! ### 2. Two-Part Triangle-Necklace Hypergraph, Rigidity, and Exact Process -/

section NecklaceConstruction

private abbrev neckP (k : ℕ) : ℕ := 3 * k

private abbrev neckQ (k : ℕ) : ℕ := 3 * (k + 1)

private abbrev neckL (k : ℕ) : ℕ := 3 * k * (k + 1) - 1

private abbrev NeckV (k : ℕ) : Type :=
  (Fin (neckP k) ⊕ Fin (neckP k)) ⊕ (Fin (neckQ k) ⊕ Fin (neckQ k))

private lemma card_neckV (k : ℕ) : Fintype.card (NeckV k) = 12 * k + 6 := by
  simp [NeckV, neckP, neckQ]; omega

private lemma neckP_ge_six {k : ℕ} (hk : 2 ≤ k) : 6 ≤ neckP k := by change 6 ≤ 3 * k; omega

private lemma neckQ_ge_nine {k : ℕ} (hk : 2 ≤ k) : 9 ≤ neckQ k := by change 9 ≤ 3 * (k + 1); omega

private lemma neckP_lt_neckL {k : ℕ} (hk : 2 ≤ k) : neckP k < neckL k := by
  have h1 : 3 * k + 1 < 3 * k * (k + 1) := by nlinarith
  change 3 * k < 3 * k * (k + 1) - 1; omega

private lemma neckQ_lt_neckL {k : ℕ} (hk : 2 ≤ k) : neckQ k < neckL k := by
  have h1 : 3 * (k + 1) + 1 < 3 * k * (k + 1) := by nlinarith
  change 3 * (k + 1) < 3 * k * (k + 1) - 1; omega

private lemma neckL_add_one {k : ℕ} (hk : 2 ≤ k) : neckL k + 1 = 3 * k * (k + 1) := by
  have : 1 ≤ 3 * k * (k + 1) := by nlinarith
  change 3 * k * (k + 1) - 1 + 1 = 3 * k * (k + 1); omega

private def modP {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : Fin (neckP k) :=
  ⟨r % neckP k, Nat.mod_lt r (by have := neckP_ge_six hk; omega)⟩

private def modQ {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : Fin (neckQ k) :=
  ⟨r % neckQ k, Nat.mod_lt r (by have := neckQ_ge_nine hk; omega)⟩

private lemma nextFin_modP {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    nextFin (modP hk r) = modP hk (r + 1) := by
  apply Fin.ext; change (r % neckP k + 1) % neckP k = (r + 1) % neckP k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma nextFin_modQ {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    nextFin (modQ hk r) = modQ hk (r + 1) := by
  apply Fin.ext; change (r % neckQ k + 1) % neckQ k = (r + 1) % neckQ k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma modP_mod_three {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : (modP hk r).1 % 3 = r % 3 :=
  Nat.mod_mod_of_dvd r ⟨k, rfl⟩

private lemma modQ_mod_three {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : (modQ hk r).1 % 3 = r % 3 :=
  Nat.mod_mod_of_dvd r ⟨k + 1, rfl⟩

private lemma modPQ_eq_of_le {k r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hr₂ : r₂ < 3 * k * (k + 1))
    (hp : r₁ % neckP k = r₂ % neckP k) (hq : r₁ % neckQ k = r₂ % neckQ k) : r₁ = r₂ := by
  have hdvd : ∀ m, r₁ % m = r₂ % m → m ∣ r₂ - r₁ := fun m hm ↦ ⟨r₂ / m - r₁ / m, by
    have h1 := Nat.div_add_mod r₁ m; have h2 := Nat.div_add_mod r₂ m
    have hdiv : r₁ / m ≤ r₂ / m := Nat.div_le_div_right hle
    rw [Nat.mul_sub]; omega⟩
  rcases hdvd (neckP k) hp with ⟨a, ha⟩; rcases hdvd (neckQ k) hq with ⟨b, hb⟩
  have hab : k * a = (k + 1) * b := by
    have h3 : 3 * (k * a) = 3 * ((k + 1) * b) := by
      have : neckP k * a = neckQ k * b := ha.symm.trans hb
      change 3 * k * a = 3 * (k + 1) * b at this; linarith
    omega
  have hcop : Nat.Coprime (k + 1) k :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)).symm
  rcases hcop.dvd_of_dvd_mul_left ⟨b, hab⟩ with ⟨c, rfl⟩
  have hzero : c = 0 := by
    by_contra hc; have h1 : 1 ≤ c := Nat.pos_of_ne_zero hc
    have : 3 * k * (k + 1) ≤ r₂ - r₁ := by
      rw [ha]; change 3 * k * (k + 1) ≤ 3 * k * ((k + 1) * c); nlinarith
    omega
  subst hzero; simp only [mul_zero] at ha; omega

private lemma modPQ_injective {k : ℕ} (hk : 2 ≤ k) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 3 * k * (k + 1)) (hr₂ : r₂ < 3 * k * (k + 1))
    (hp : modP hk r₁ = modP hk r₂) (hq : modQ hk r₁ = modQ hk r₂) : r₁ = r₂ := by
  have hp' : r₁ % neckP k = r₂ % neckP k := congrArg Fin.val hp
  have hq' : r₁ % neckQ k = r₂ % neckQ k := congrArg Fin.val hq
  rcases le_total r₁ r₂ with h | h
  exacts [modPQ_eq_of_le h hr₂ hp' hq', (modPQ_eq_of_le h hr₁ hp'.symm hq'.symm).symm]

private def neckH {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : Set (NeckV k) :=
  Sum.inl '' neckTri (modP hk r) ∪ Sum.inr '' neckTri (modQ hk r)

private lemma inl_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r : ℕ}
    {u : Fin (neckP k) ⊕ Fin (neckP k)} : Sum.inl u ∈ neckH hk r ↔ u ∈ neckTri (modP hk r) := by
  simp [neckH]

private lemma inr_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r : ℕ}
    {v : Fin (neckQ k) ⊕ Fin (neckQ k)} : Sum.inr v ∈ neckH hk r ↔ v ∈ neckTri (modQ hk r) := by
  simp [neckH]

private lemma inl_inr_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r : ℕ} {i : Fin (neckP k)} :
    Sum.inl (Sum.inr i) ∈ neckH hk r ↔ modP hk r = i := by
  rw [inl_mem_neckH_iff, inr_mem_neckTri_iff, eq_comm]

private lemma inr_inr_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r : ℕ} {j : Fin (neckQ k)} :
    Sum.inr (Sum.inr j) ∈ neckH hk r ↔ modQ hk r = j := by
  rw [inr_mem_neckH_iff, inr_mem_neckTri_iff, eq_comm]

private lemma inl_inl_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r : ℕ} {a : Fin (neckP k)} :
    Sum.inl (Sum.inl a) ∈ neckH hk r ↔ modP hk r = a ∨ modP hk (r + 1) = a := by
  rw [inl_mem_neckH_iff, inl_mem_neckTri_iff, nextFin_modP, eq_comm, eq_comm (a := a)]

private lemma inr_inl_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r : ℕ} {b : Fin (neckQ k)} :
    Sum.inr (Sum.inl b) ∈ neckH hk r ↔ modQ hk r = b ∨ modQ hk (r + 1) = b := by
  rw [inr_mem_neckH_iff, inl_mem_neckTri_iff, nextFin_modQ, eq_comm, eq_comm (a := b)]

private def neckHFn {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : Fin 6 → NeckV k
  | 0 => Sum.inl (Sum.inl (modP hk t))
  | 1 => Sum.inl (Sum.inl (modP hk (t + 1)))
  | 2 => Sum.inl (Sum.inr (modP hk t))
  | 3 => Sum.inr (Sum.inl (modQ hk t))
  | 4 => Sum.inr (Sum.inl (modQ hk (t + 1)))
  | 5 => Sum.inr (Sum.inr (modQ hk t))

private lemma neckHFn_injective {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    Function.Injective (neckHFn hk t) := by
  have hp : modP hk t ≠ modP hk (t + 1) := by
    rw [← nextFin_modP hk t]; exact (nextFin_ne_self (by have := neckP_ge_six hk; omega) _).symm
  have hq : modQ hk t ≠ modQ hk (t + 1) := by
    rw [← nextFin_modQ hk t]; exact (nextFin_ne_self (by have := neckQ_ge_nine hk; omega) _).symm
  intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [neckHFn]

private lemma neckHFn_mem_neckH {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (x : Fin 6) :
    neckHFn hk t x ∈ neckH hk t := by
  fin_cases x
  exacts [(inl_inl_mem_neckH_iff hk).mpr (.inl rfl), (inl_inl_mem_neckH_iff hk).mpr (.inr rfl),
    (inl_inr_mem_neckH_iff hk).mpr rfl, (inr_inl_mem_neckH_iff hk).mpr (.inl rfl),
    (inr_inl_mem_neckH_iff hk).mpr (.inr rfl), (inr_inr_mem_neckH_iff hk).mpr rfl]

private lemma range_eq_neckH_of_mem {k : ℕ} (hk : 2 ≤ k) {φ : Fin 6 ↪ NeckV k} {r : ℕ}
    (hsub : ∀ x : Fin 6, φ x ∈ neckH hk r) : Set.range φ = neckH hk r := by
  let t : Finset (NeckV k) := Finset.univ.image (neckHFn hk r)
  have ht_eq : (t : Set (NeckV k)) = neckH hk r := by
    ext z; simp only [t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨by rintro ⟨x, rfl⟩; exact neckHFn_mem_neckH hk r x, fun hz ↦ ?_⟩
    cases z with
    | inl u =>
      rw [inl_mem_neckH_iff, mem_neckTri_iff, nextFin_modP] at hz
      rcases hz with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    | inr v =>
      rw [inr_mem_neckH_iff, mem_neckTri_iff, nextFin_modQ] at hz
      rcases hz with rfl | rfl | rfl; exacts [⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  have hsub' : Finset.univ.image φ ⊆ t := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨x, -, rfl⟩
    exact Finset.mem_coe.mp (ht_eq.symm ▸ hsub x)
  have hcard_t : t.card ≤ 6 := Finset.card_image_le.trans (by simp)
  have hcard_φ : (Finset.univ.image φ).card = 6 := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image φ = t := Finset.eq_of_subset_of_card_le hsub' (by omega)
  rw [← ht_eq, ← heq]; simp

private def neckStar {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (NeckV k) where
  Adj u v := u ≠ v ∧ ∃ r < neckL k, u ∈ neckH hk r ∧ v ∈ neckH hk r
  symm := ⟨fun _ _ ⟨hne, r, hr, hu, hv⟩ ↦ ⟨hne.symm, r, hr, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma neckStar_adj_inl {k : ℕ} (hk : 2 ≤ k) {u v : Fin (neckP k) ⊕ Fin (neckP k)} :
    (neckStar hk).Adj (Sum.inl u) (Sum.inl v) ↔ (triangleNecklace (neckP k)).Adj u v := by
  constructor
  · rintro ⟨hne, r, -, hu, hv⟩
    exact ⟨fun h ↦ hne (congrArg Sum.inl h), modP hk r,
      (inl_mem_neckH_iff hk).mp hu, (inl_mem_neckH_iff hk).mp hv⟩
  · rintro ⟨hne, i, hu, hv⟩
    have hi : modP hk i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    refine ⟨fun h ↦ hne (Sum.inl.inj h), i.1, lt_trans i.2 (neckP_lt_neckL hk), ?_, ?_⟩
    · rw [inl_mem_neckH_iff, hi]; exact hu
    · rw [inl_mem_neckH_iff, hi]; exact hv

private lemma neckStar_adj_inr {k : ℕ} (hk : 2 ≤ k) {u v : Fin (neckQ k) ⊕ Fin (neckQ k)} :
    (neckStar hk).Adj (Sum.inr u) (Sum.inr v) ↔ (triangleNecklace (neckQ k)).Adj u v := by
  constructor
  · rintro ⟨hne, r, -, hu, hv⟩
    exact ⟨fun h ↦ hne (congrArg Sum.inr h), modQ hk r,
      (inr_mem_neckH_iff hk).mp hu, (inr_mem_neckH_iff hk).mp hv⟩
  · rintro ⟨hne, j, hu, hv⟩
    have hj : modQ hk j.1 = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    refine ⟨fun h ↦ hne (Sum.inr.inj h), j.1, lt_trans j.2 (neckQ_lt_neckL hk), ?_, ?_⟩
    · rw [inr_mem_neckH_iff, hj]; exact hu
    · rw [inr_mem_neckH_iff, hj]; exact hv

private lemma card_filter_side_le_three {k n m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    {φ : Fin n ↪ NeckV k} {a b : Fin n} (p : NeckV k → Bool)
    (inj : (Fin m ⊕ Fin m) → NeckV k)
    (hex : ∀ z : NeckV k, p z = true → ∃ u, z = inj u)
    (hadj : ∀ u v, (neckStar hk).Adj (inj u) (inj v) → (triangleNecklace m).Adj u v)
    (hφ : ∀ ⦃x y : Fin n⦄, x ≠ y → s(x, y) ≠ s(a, b) → (neckStar hk).Adj (φ x) (φ y)) :
    (Finset.univ.filter fun x : Fin n ↦ p (φ x)).card ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ (Finset.univ.filter fun x : Fin n ↦ p (φ x)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  let eqv : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let e : Fin 4 ↪ Fin n := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  have hside : ∀ i : Fin 4, ∃ u, φ (e i) = inj u :=
    fun i ↦ hex (φ (e i)) (Finset.mem_filter.mp (hTsub (eqv i).2)).2
  choose g hg using hside
  let gEmb : Fin 4 ↪ Fin m ⊕ Fin m :=
    ⟨g, fun i j hij ↦ e.injective (φ.injective (by rw [hg i, hg j, hij]))⟩
  have hstep : ∀ ⦃x y : Fin 4⦄, x ≠ y → s(e x, e y) ≠ s(a, b) →
      (triangleNecklace m).Adj (gEmb x) (gEmb y) := fun x y hxy hne ↦ by
    have h := hφ (e.injective.ne hxy) hne; rw [hg x, hg y] at h; exact hadj _ _ h
  by_cases hab : ∃ i₀ j₀ : Fin 4, e i₀ = a ∧ e j₀ = b
  · rcases hab with ⟨i₀, j₀, hi₀, hj₀⟩
    refine triangleNecklace_diamond_free hm (f := gEmb) (a := i₀) (b := j₀) fun x y hxy hne ↦
      hstep hxy fun heq ↦ hne ?_
    rw [← hi₀, ← hj₀] at heq; exact Sym2.map.injective e.injective (by simpa using heq)
  · refine triangleNecklace_diamond_free hm (f := gEmb) (a := 0) (b := 0) fun x y hxy _ ↦
      hstep hxy fun heq ↦ ?_
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [hab ⟨x, y, hx, hy⟩, hab ⟨y, x, hy, hx⟩]

private lemma card_filter_left_add_right {n : ℕ} {α β : Type*} (φ : Fin n → α ⊕ β) :
    (Finset.univ.filter fun x : Fin n ↦ (φ x).isLeft).card +
      (Finset.univ.filter fun x : Fin n ↦ (φ x).isRight).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin n ↦ (φ x).isLeft)
      (Finset.univ.filter fun x : Fin n ↦ (φ x).isRight) := by
    rw [Finset.disjoint_filter]; intro x _ hL hR; cases h : φ x <;> simp [h] at hL hR
  have hunion : (Finset.univ.filter fun x : Fin n ↦ (φ x).isLeft) ∪
      (Finset.univ.filter fun x : Fin n ↦ (φ x).isRight) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases φ x <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma neckStar_k7_free {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin 7)).Free (neckStar hk) := by
  rintro ⟨ψ⟩
  have hL := card_filter_side_le_three hk (by have := neckP_ge_six hk; omega) (φ := ψ.toEmbedding)
    (a := 0) (b := 0) Sum.isLeft Sum.inl
    (fun z hz ↦ by cases z with | inl u => exact ⟨u, rfl⟩ | inr v => simp at hz)
    (fun _ _ h ↦ (neckStar_adj_inl hk).mp h) (fun x y hxy _ ↦ ψ.toHom.map_adj hxy)
  have hR := card_filter_side_le_three hk (by have := neckQ_ge_nine hk; omega) (φ := ψ.toEmbedding)
    (a := 0) (b := 0) Sum.isRight Sum.inr
    (fun z hz ↦ by cases z with | inl u => simp at hz | inr v => exact ⟨v, rfl⟩)
    (fun _ _ h ↦ (neckStar_adj_inr hk).mp h) (fun x y hxy _ ↦ ψ.toHom.map_adj hxy)
  have hsum := card_filter_left_add_right (φ := ψ.toEmbedding)
  omega

private lemma tri_of_complete_side {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) {φ : Fin 6 ↪ NeckV k}
    (p : NeckV k → Bool) (inj : (Fin m ⊕ Fin m) → NeckV k) (hinj : Function.Injective inj)
    (hp_inj : ∀ u, p (inj u) = true) (hex : ∀ z, p z = true → ∃ u, z = inj u)
    (hadj : ∀ u v, (neckStar hk).Adj (inj u) (inj v) → (triangleNecklace m).Adj u v)
    (hcard : (Finset.univ.filter fun x : Fin 6 ↦ p (φ x)).card = 3)
    (hcomp : ∀ x y : Fin 6, x ≠ y → p (φ x) = true → p (φ y) = true →
      (neckStar hk).Adj (φ x) (φ y)) :
    ∃ i : Fin m, ∀ u : Fin m ⊕ Fin m, (∃ x : Fin 6, φ x = inj u) ↔ u ∈ neckTri i := by
  obtain ⟨c₁, c₂, c₃, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp hcard
  have hget : ∀ x ∈ ({c₁, c₂, c₃} : Finset (Fin 6)), ∃ u, φ x = inj u := fun x hx ↦
    hex (φ x) (Finset.mem_filter.mp (show x ∈ Finset.univ.filter _ from hS ▸ hx)).2
  obtain ⟨u₁, hc1⟩ := hget c₁ (by simp)
  obtain ⟨u₂, hc2⟩ := hget c₂ (by simp)
  obtain ⟨u₃, hc3⟩ := hget c₃ (by simp)
  have htri : ∀ {x y ux uy}, x ≠ y → φ x = inj ux → φ y = inj uy →
      (triangleNecklace m).Adj ux uy := fun hxy hx hy ↦ by
    have h := hcomp _ _ hxy (by rw [hx, hp_inj]) (by rw [hy, hp_inj])
    rw [hx, hy] at h; exact hadj _ _ h
  obtain ⟨i, hu1, hu2, hu3⟩ := triangleNecklace_triangle hm
    (htri h12 hc1 hc2) (htri h13 hc1 hc3) (htri h23 hc2 hc3)
  have hUeq := neckTri_eq_of_three_mem
    (fun h ↦ h12 (φ.injective (by rw [hc1, hc2, h])))
    (fun h ↦ h13 (φ.injective (by rw [hc1, hc3, h])))
    (fun h ↦ h23 (φ.injective (by rw [hc2, hc3, h]))) hu1 hu2 hu3
  refine ⟨i, fun u ↦ ⟨?_, fun hu ↦ ?_⟩⟩
  · rintro ⟨x, hx⟩
    have hmem : x ∈ ({c₁, c₂, c₃} : Finset (Fin 6)) := by rw [← hS]; simp [hx, hp_inj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [hinj (hx.symm.trans hc1)]; exact hu1
    · rw [hinj (hx.symm.trans hc2)]; exact hu2
    · rw [hinj (hx.symm.trans hc3)]; exact hu3
  · rw [← hUeq] at hu
    rcases hu with rfl | rfl | rfl; exacts [⟨c₁, hc1⟩, ⟨c₂, hc2⟩, ⟨c₃, hc3⟩]

private lemma exists_mem_ne_two {α : Type*} {s : Finset α}
    (hs : s.card = 3) (a b : α) : ∃ c ∈ s, c ≠ a ∧ c ≠ b := by
  classical
  have h1 : 1 ≤ ((s.erase a).erase b).card := by
    have ha := Finset.pred_card_le_card_erase (s := s) (a := a)
    have hb := Finset.pred_card_le_card_erase (s := s.erase a) (a := b); omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h1
  obtain ⟨hcb, hca, hcs⟩ := by simpa [Finset.mem_erase] using hc
  exact ⟨c, hcs, hca, hcb⟩

private lemma sum_isLeft_elim {α β : Type*} : ∀ z : α ⊕ β, z.isLeft = true → ∃ u, z = Sum.inl u
  | Sum.inl u, _ => ⟨u, rfl⟩
  | Sum.inr _, h => by simp at h

private lemma sum_isRight_elim {α β : Type*} : ∀ z : α ⊕ β, z.isRight = true → ∃ v, z = Sum.inr v
  | Sum.inl _, h => by simp at h
  | Sum.inr v, _ => ⟨v, rfl⟩

private lemma neckStar_rigidity_cross {k : ℕ} (hk : 2 ≤ k) {a b : Fin 6} {φ : Fin 6 ↪ NeckV k}
    (hφ : ∀ ⦃x y : Fin 6⦄, x ≠ y → s(x, y) ≠ s(a, b) → (neckStar hk).Adj (φ x) (φ y))
    (hSL : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isLeft).card = 3)
    (hSR : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isRight).card = 3)
    (hside : (φ a).isLeft ≠ (φ b).isLeft) :
    ∃ r < neckL k, Set.range φ = neckH hk r := by
  obtain ⟨i, hi⟩ := tri_of_complete_side hk (by have := neckP_ge_six hk; omega) Sum.isLeft Sum.inl
    Sum.inl_injective (fun _ ↦ rfl) sum_isLeft_elim (fun _ _ h ↦ (neckStar_adj_inl hk).mp h) hSL
    fun x y hxy hx hy ↦ hφ hxy fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hside (hx.trans hy.symm), hside (hy.trans hx.symm)]
  obtain ⟨j, hj⟩ := tri_of_complete_side hk (by have := neckQ_ge_nine hk; omega) Sum.isRight Sum.inr
    Sum.inr_injective (fun _ ↦ rfl) sum_isRight_elim (fun _ _ h ↦ (neckStar_adj_inr hk).mp h) hSR
    fun x y hxy hx hy ↦ hφ hxy fun heq ↦ by
      have hx' : (φ x).isLeft = false := by cases h : φ x <;> simp [h] at hx ⊢
      have hy' : (φ y).isLeft = false := by cases h : φ y <;> simp [h] at hy ⊢
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hside (hx'.trans hy'.symm), hside (hy'.trans hx'.symm)]
  have hconclude : ∀ r < neckL k, modP hk r = i → modQ hk r = j →
      ∃ r' < neckL k, Set.range φ = neckH hk r' := fun r hr hri hrj ↦
    ⟨r, hr, range_eq_neckH_of_mem hk fun x ↦ by
      cases hx : φ x with
      | inl u => rw [inl_mem_neckH_iff, hri]; exact (hi u).mp ⟨x, hx⟩
      | inr v => rw [inr_mem_neckH_iff, hrj]; exact (hj v).mp ⟨x, hx⟩⟩
  obtain ⟨xy, hxy⟩ := (hi (Sum.inr i)).mpr (by simp [neckTri])
  obtain ⟨zy, hzy⟩ := (hj (Sum.inr j)).mpr (by simp [neckTri])
  by_cases hmiss : s(xy, zy) = s(a, b)
  · obtain ⟨z1, hz1⟩ := (hj (Sum.inl j)).mpr (by simp [neckTri])
    obtain ⟨z2, hz2⟩ := (hj (Sum.inl (nextFin j))).mpr (by simp [neckTri])
    have hsne : ∀ z w, φ z = Sum.inr w → w ≠ Sum.inr j → xy ≠ z ∧ s(xy, z) ≠ s(a, b) :=
      fun z w hz hw ↦ ⟨fun h ↦ by simp [h, hz] at hxy, by
        rw [← hmiss]; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩
        · rw [h, hzy] at hz; exact hw (Sum.inr.inj hz.symm)
        · simp [h, hzy] at hxy⟩
    have h1 := hsne z1 (Sum.inl j) hz1 (by simp)
    have h2 := hsne z2 (Sum.inl (nextFin j)) hz2 (by simp)
    have hadj1 := hφ h1.1 h1.2; have hadj2 := hφ h2.1 h2.2
    rw [hxy, hz1] at hadj1; rw [hxy, hz2] at hadj2
    rcases hadj1 with ⟨-, t₁, ht₁, ht₁L, ht₁R⟩; rcases hadj2 with ⟨-, t₂, ht₂, ht₂L, ht₂R⟩
    rw [inl_inr_mem_neckH_iff] at ht₁L ht₂L; rw [inr_inl_mem_neckH_iff] at ht₁R ht₂R
    rcases ht₁R with ht₁j | ht₁j
    · exact hconclude t₁ ht₁ ht₁L ht₁j
    · rcases ht₂R with ht₂j | ht₂j
      · exfalso
        have hm1 : t₁ % 3 = i.1 % 3 := by rw [← modP_mod_three hk t₁, ht₁L]
        have hm2 : t₂ % 3 = i.1 % 3 := by rw [← modP_mod_three hk t₂, ht₂L]
        have hm3 : (t₁ + 1) % 3 = j.1 % 3 := by rw [← modQ_mod_three hk (t₁ + 1), ht₁j]
        have hm4 : t₂ % 3 = (j.1 + 1) % 3 := by
          rw [← modQ_mod_three hk t₂, ht₂j, nextFin_mod_three ⟨k + 1, rfl⟩]
        omega
      · rw [← nextFin_modQ hk t₂] at ht₂j; exact hconclude t₂ ht₂ ht₂L (nextFin_injective ht₂j)
  · have hadj := hφ (fun h ↦ by simp [h, hzy] at hxy) hmiss
    rw [hxy, hzy] at hadj; rcases hadj with ⟨-, r, hr, hrL, hrR⟩
    exact hconclude r hr ((inl_inr_mem_neckH_iff hk).mp hrL) ((inr_inr_mem_neckH_iff hk).mp hrR)

private lemma neckStar_rigidity_left {k : ℕ} (hk : 2 ≤ k) {a b : Fin 6} {φ : Fin 6 ↪ NeckV k}
    (hφ : ∀ ⦃x y : Fin 6⦄, x ≠ y → s(x, y) ≠ s(a, b) → (neckStar hk).Adj (φ x) (φ y))
    (hSL : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isLeft).card = 3)
    (hSR : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isRight).card = 3)
    (haL : (φ a).isLeft = true) (hbL : (φ b).isLeft = true) :
    ∃ r < neckL k, Set.range φ = neckH hk r := by
  obtain ⟨j, hj⟩ := tri_of_complete_side hk (by have := neckQ_ge_nine hk; omega) Sum.isRight Sum.inr
    Sum.inr_injective (fun _ ↦ rfl) sum_isRight_elim (fun _ _ h ↦ (neckStar_adj_inr hk).mp h) hSR
    fun x y hxy hx _ ↦ hφ hxy fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases h : φ x <;> simp [h] at hx haL hbL
  obtain ⟨zy, hzy⟩ := (hj (Sum.inr j)).mpr (by simp [neckTri])
  have hstep : ∀ x u, φ x = Sum.inl u →
      ∃ r < neckL k, u ∈ neckTri (modP hk r) ∧ modQ hk r = j := fun x u hxu ↦ by
    have hsne : s(x, zy) ≠ s(a, b) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [← h, hzy] at haL hbL
    have hadj := hφ (fun h ↦ by simp [h, hzy] at hxu) hsne; rw [hxu, hzy] at hadj
    rcases hadj with ⟨-, r, hr, hrL, hrR⟩
    exact ⟨r, hr, (inl_mem_neckH_iff hk).mp hrL, (inr_inr_mem_neckH_iff hk).mp hrR⟩
  obtain ⟨c, hcSL, hca, hcb⟩ := exists_mem_ne_two hSL a b
  obtain ⟨uc, hφc⟩ := sum_isLeft_elim (φ c) (Finset.mem_filter.mp hcSL).2
  obtain ⟨rc, hrc, huc, hqrc⟩ := hstep c uc hφc
  refine ⟨rc, hrc, range_eq_neckH_of_mem hk fun x ↦ ?_⟩
  cases hx : φ x with
  | inr v => rw [inr_mem_neckH_iff, hqrc]; exact (hj v).mp ⟨x, hx⟩
  | inl u =>
    rw [inl_mem_neckH_iff]; by_cases hxc : x = c
    · subst hxc; rw [hφc] at hx; cases hx; exact huc
    · obtain ⟨rx, -, hux, hqrx⟩ := hstep x u hx
      have hsne : s(x, c) ≠ s(a, b) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨-, h⟩; exacts [hcb h, hca h]
      have hadj := hφ hxc hsne; rw [hx, hφc, neckStar_adj_inl] at hadj
      have hmod : (modP hk rx).1 % 3 = (modP hk rc).1 % 3 := by
        rw [modP_mod_three, modP_mod_three, ← modQ_mod_three hk rx, ← modQ_mod_three hk rc,
          hqrx, hqrc]
      rwa [← triangleNecklace_mod_three_sep ⟨k, rfl⟩ hmod hux huc hadj]

private lemma neckStar_rigidity_right {k : ℕ} (hk : 2 ≤ k) {a b : Fin 6} {φ : Fin 6 ↪ NeckV k}
    (hφ : ∀ ⦃x y : Fin 6⦄, x ≠ y → s(x, y) ≠ s(a, b) → (neckStar hk).Adj (φ x) (φ y))
    (hSL : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isLeft).card = 3)
    (hSR : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isRight).card = 3)
    (haL : (φ a).isLeft = false) (hbL : (φ b).isLeft = false) :
    ∃ r < neckL k, Set.range φ = neckH hk r := by
  obtain ⟨i, hi⟩ := tri_of_complete_side hk (by have := neckP_ge_six hk; omega) Sum.isLeft Sum.inl
    Sum.inl_injective (fun _ ↦ rfl) sum_isLeft_elim (fun _ _ h ↦ (neckStar_adj_inl hk).mp h) hSL
    fun x y hxy hx _ ↦ hφ hxy fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hx] at haL hbL
  obtain ⟨xy, hxy⟩ := (hi (Sum.inr i)).mpr (by simp [neckTri])
  have hstep : ∀ y v, φ y = Sum.inr v →
      ∃ r < neckL k, modP hk r = i ∧ v ∈ neckTri (modQ hk r) := fun y v hyv ↦ by
    have hsne : s(xy, y) ≠ s(a, b) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [← h, hxy] at haL hbL
    have hadj := hφ (fun h ↦ by simp [h, hyv] at hxy) hsne; rw [hxy, hyv] at hadj
    rcases hadj with ⟨-, r, hr, hrL, hrR⟩
    exact ⟨r, hr, (inl_inr_mem_neckH_iff hk).mp hrL, (inr_mem_neckH_iff hk).mp hrR⟩
  obtain ⟨c, hcSR, hca, hcb⟩ := exists_mem_ne_two hSR a b
  obtain ⟨vc, hφc⟩ := sum_isRight_elim (φ c) (Finset.mem_filter.mp hcSR).2
  obtain ⟨rc, hrc, hprc, hvc⟩ := hstep c vc hφc
  refine ⟨rc, hrc, range_eq_neckH_of_mem hk fun x ↦ ?_⟩
  cases hx : φ x with
  | inl u => rw [inl_mem_neckH_iff, hprc]; exact (hi u).mp ⟨x, hx⟩
  | inr v =>
    rw [inr_mem_neckH_iff]; by_cases hxc : x = c
    · subst hxc; rw [hφc] at hx; cases hx; exact hvc
    · obtain ⟨rx, -, hprx, hvx⟩ := hstep x v hx
      have hsne : s(x, c) ≠ s(a, b) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨-, h⟩; exacts [hcb h, hca h]
      have hadj := hφ hxc hsne; rw [hx, hφc, neckStar_adj_inr] at hadj
      have hmod : (modQ hk rx).1 % 3 = (modQ hk rc).1 % 3 := by
        rw [modQ_mod_three, modQ_mod_three, ← modP_mod_three hk rx, ← modP_mod_three hk rc,
          hprx, hprc]
      rwa [← triangleNecklace_mod_three_sep ⟨k + 1, rfl⟩ hmod hvx hvc hadj]

private lemma neckStar_rigidity {k : ℕ} (hk : 2 ≤ k) {a b : Fin 6} {φ : Fin 6 ↪ NeckV k}
    (hφ : ∀ ⦃x y : Fin 6⦄, x ≠ y → s(x, y) ≠ s(a, b) → (neckStar hk).Adj (φ x) (φ y)) :
    ∃ r < neckL k, Set.range φ = neckH hk r := by
  have hSL_le := card_filter_side_le_three hk (by have := neckP_ge_six hk; omega) Sum.isLeft Sum.inl
    sum_isLeft_elim (fun _ _ h ↦ (neckStar_adj_inl hk).mp h) hφ
  have hSR_le := card_filter_side_le_three hk (by have := neckQ_ge_nine hk; omega) Sum.isRight
    Sum.inr sum_isRight_elim (fun _ _ h ↦ (neckStar_adj_inr hk).mp h) hφ
  have hsum := card_filter_left_add_right φ
  have hSL : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isLeft).card = 3 := by omega
  have hSR : (Finset.univ.filter fun x : Fin 6 ↦ (φ x).isRight).card = 3 := by omega
  by_cases hside : (φ a).isLeft ≠ (φ b).isLeft
  · exact neckStar_rigidity_cross hk hφ hSL hSR hside
  · push Not at hside
    cases haL : (φ a).isLeft with
    | true => exact neckStar_rigidity_left hk hφ hSL hSR haL (hside.symm.trans haL)
    | false => exact neckStar_rigidity_right hk hφ hSL hSR haL (hside.symm.trans haL)

private lemma neckStar_isBootstrapStable {k : ℕ} (hk : 2 ≤ k) :
    (neckStar hk).IsBootstrapStable (completeGraph (Fin 6)) := by
  rw [isBootstrapStable_iff]; refine le_antisymm ?_ (le_bootstrapStep _ _)
  rintro u v (hadj | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
  · exact hadj
  · obtain ⟨r, hr, hrange⟩ := neckStar_rigidity hk hφ
    exact ⟨φ.injective.ne hab, r, hr, hrange ▸ ⟨a, rfl⟩, hrange ▸ ⟨b, rfl⟩⟩

private def neckDelEdge {k : ℕ} (hk : 2 ≤ k) (s : ℕ) : Sym2 (NeckV k) :=
  s(Sum.inl (Sum.inl (modP hk (s + 1))), Sum.inr (Sum.inl (modQ hk (s + 1))))

private lemma neckDelEdge_adj_star {k : ℕ} (hk : 2 ≤ k) {s : ℕ} (hs : s < neckL k) :
    (neckStar hk).Adj (Sum.inl (Sum.inl (modP hk (s + 1))))
      (Sum.inr (Sum.inl (modQ hk (s + 1)))) :=
  ⟨by simp, s, hs, (inl_inl_mem_neckH_iff hk).mpr (.inr rfl),
    (inr_inl_mem_neckH_iff hk).mpr (.inr rfl)⟩

private lemma neckDelEdge_inj {k : ℕ} (hk : 2 ≤ k) {s₁ s₂ : ℕ}
    (hs₁ : s₁ < neckL k) (hs₂ : s₂ < neckL k)
    (heq : neckDelEdge hk s₁ = neckDelEdge hk s₂) : s₁ = s₂ := by
  simp only [neckDelEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
    or_false] at heq
  have hL1 := neckL_add_one hk
  have := modPQ_injective hk (by omega) (by omega) heq.1 heq.2; omega

private lemma neckDelEdge_mem_neckH_iff {k : ℕ} (hk : 2 ≤ k) {r s : ℕ}
    (hr : r < neckL k) (hs : s < neckL k) :
    Sum.inl (Sum.inl (modP hk (s + 1))) ∈ neckH hk r ∧
      Sum.inr (Sum.inl (modQ hk (s + 1))) ∈ neckH hk r ↔ s = r ∨ s + 1 = r := by
  rw [inl_inl_mem_neckH_iff, inr_inl_mem_neckH_iff]
  refine ⟨?_, by rintro (rfl | rfl); exacts [⟨.inr rfl, .inr rfl⟩, ⟨.inl rfl, .inl rfl⟩]⟩
  rintro ⟨hp, hq⟩; have hL1 := neckL_add_one hk
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact .inr (modPQ_injective hk (by omega) (by omega) hp hq).symm
  · have h1 : r % 3 = (s + 1) % 3 := by rw [← modP_mod_three hk r, ← modP_mod_three hk (s + 1), hp]
    have h2 : (r + 1) % 3 = (s + 1) % 3 := by
      rw [← modQ_mod_three hk (r + 1), ← modQ_mod_three hk (s + 1), hq]
    omega
  · have h1 : (r + 1) % 3 = (s + 1) % 3 := by
      rw [← modP_mod_three hk (r + 1), ← modP_mod_three hk (s + 1), hp]
    have h2 : r % 3 = (s + 1) % 3 := by rw [← modQ_mod_three hk r, ← modQ_mod_three hk (s + 1), hq]
    omega
  · have := modPQ_injective hk (by omega) (by omega) hp hq; exact .inl (by omega)

private def neckInit {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (NeckV k) where
  Adj u v := (neckStar hk).Adj u v ∧ ∀ s < neckL k, s(u, v) ≠ neckDelEdge hk s
  symm := ⟨fun _ _ ⟨hadj, hne⟩ ↦ ⟨hadj.symm, fun s hs h ↦ hne s hs (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (neckStar hk).loopless.irrefl _ hadj⟩

private lemma neckInit_iter_adj {k : ℕ} (hk : 2 ≤ k) :
    ∀ {t : ℕ}, t ≤ neckL k → ∀ u v : NeckV k,
      ((neckInit hk).bootstrapIter (completeGraph (Fin 6)) t).Adj u v ↔
        (neckStar hk).Adj u v ∧ ∀ s, t ≤ s → s < neckL k → s(u, v) ≠ neckDelEdge hk s := by
  intro t; induction t with
  | zero => intro _ u v; simp [neckInit]
  | succ t ih =>
    intro ht u v
    have iht := ih (Nat.le_of_succ_le ht)
    have htle : (neckInit hk).bootstrapIter (completeGraph (Fin 6)) t ≤ neckStar hk :=
      fun x y h ↦ (iht x y).mp h |>.1
    rw [bootstrapIter_succ, bootstrapStep_adj]; constructor
    · rintro (hadj | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
      · obtain ⟨hstar, hfor⟩ := (iht u v).mp hadj
        exact ⟨hstar, fun s hts hs ↦ hfor s (Nat.le_of_succ_le hts) hs⟩
      · obtain ⟨r, hr, hrange⟩ := neckStar_rigidity hk (fun x y hxy hne ↦ htle (hφ hxy hne))
        refine ⟨⟨φ.injective.ne hab, r, hr, hrange ▸ ⟨a, rfl⟩, hrange ▸ ⟨b, rfl⟩⟩,
          fun s hts hs heq ↦ ?_⟩
        have hs_mem : Sum.inl (Sum.inl (modP hk (s + 1))) ∈ neckH hk r ∧
            Sum.inr (Sum.inl (modQ hk (s + 1))) ∈ neckH hk r := by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [⟨h1 ▸ hrange ▸ ⟨a, rfl⟩, h2 ▸ hrange ▸ ⟨b, rfl⟩⟩,
            ⟨h2 ▸ hrange ▸ ⟨b, rfl⟩, h1 ▸ hrange ▸ ⟨a, rfl⟩⟩]
        have hmiss_other : ∀ s' < neckL k, t ≤ s' → s' ≠ s →
            Sum.inl (Sum.inl (modP hk (s' + 1))) ∈ neckH hk r →
            Sum.inr (Sum.inl (modQ hk (s' + 1))) ∈ neckH hk r → False :=
          fun s' hs' hts' hne' h1 h2 ↦ by
            rw [← hrange] at h1 h2; rcases h1 with ⟨x, hx⟩; rcases h2 with ⟨y, hy⟩
            have hxy : x ≠ y := fun h ↦ by simp [h, hy] at hx
            have hpair_ne : s(x, y) ≠ s(a, b) := fun hpair ↦ by
              have hmap : s(φ x, φ y) = s(φ a, φ b) := by simpa using congrArg (Sym2.map φ) hpair
              rw [hx, hy, heq] at hmap; exact hne' (neckDelEdge_inj hk hs' hs hmap)
            exact ((iht (φ x) (φ y)).mp (hφ hxy hpair_ne)).2 s' hts' hs' (by rw [hx, hy]; rfl)
        rcases (neckDelEdge_mem_neckH_iff hk hr hs).mp hs_mem with rfl | hsr
        · have hs1 : s - 1 < neckL k := by omega
          have hmem' := (neckDelEdge_mem_neckH_iff hk hr hs1).mpr (.inr (by omega))
          exact hmiss_other (s - 1) hs1 (by omega) (by omega) hmem'.1 hmem'.2
        · have hmem' := (neckDelEdge_mem_neckH_iff hk hr hr).mpr (.inl rfl)
          exact hmiss_other r hr (by omega) (by omega) hmem'.1 hmem'.2
    · rintro ⟨hstar, hfor⟩
      by_cases hteq : s(u, v) = neckDelEdge hk t
      · right; let φ : Fin 6 ↪ NeckV k := ⟨neckHFn hk t, neckHFn_injective hk t⟩
        have hbuild : ∀ (a b : Fin 6), a ≠ b → φ a = u → φ b = v →
            ∃ (a' b' : Fin 6) (_ : (completeGraph (Fin 6)).Adj a' b') (ψ : Fin 6 ↪ NeckV k),
              ψ a' = u ∧ ψ b' = v ∧
              ∀ ⦃x y : Fin 6⦄, (completeGraph (Fin 6)).Adj x y → s(x, y) ≠ s(a', b') →
                ((neckInit hk).bootstrapIter (completeGraph (Fin 6)) t).Adj (ψ x) (ψ y) :=
          fun a b hab ha hb ↦ ⟨a, b, hab, φ, ha, hb, fun x y hxy hne ↦ (iht (φ x) (φ y)).mpr
            ⟨⟨φ.injective.ne hxy, t, ht, neckHFn_mem_neckH hk t x, neckHFn_mem_neckH hk t y⟩,
            fun s hts hs hseq ↦ by
              have hmem : Sum.inl (Sum.inl (modP hk (s + 1))) ∈ neckH hk t ∧
                  Sum.inr (Sum.inl (modQ hk (s + 1))) ∈ neckH hk t := by
                rcases Sym2.eq_iff.mp hseq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                exacts [⟨hx ▸ neckHFn_mem_neckH hk t x, hy ▸ neckHFn_mem_neckH hk t y⟩,
                  ⟨hy ▸ neckHFn_mem_neckH hk t y, hx ▸ neckHFn_mem_neckH hk t x⟩]
              rcases (neckDelEdge_mem_neckH_iff hk ht hs).mp hmem with rfl | hst
              · apply hne
                have hpair : s(φ x, φ y) = s(φ a, φ b) := by rw [hseq, ← hteq, ha, hb]
                exact Sym2.map.injective φ.injective (by simpa using hpair)
              · omega⟩⟩
        rcases Sym2.eq_iff.mp hteq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        exacts [hbuild 1 4 (by decide) hu.symm hv.symm, hbuild 4 1 (by decide) hu.symm hv.symm]
      · left; refine (iht u v).mpr ⟨hstar, fun s hts hs ↦ ?_⟩
        by_cases hst : s = t; exacts [hst ▸ hteq, hfor s (by omega) hs]

private lemma neckInit_bootstrapTime {k : ℕ} (hk : 2 ≤ k) :
    (neckInit hk).bootstrapTime (completeGraph (Fin 6)) = neckL k := by
  have hL : (neckInit hk).bootstrapIter (completeGraph (Fin 6)) (neckL k) = neckStar hk := by
    ext u v; rw [neckInit_iter_adj hk le_rfl]; simp only [and_iff_left_iff_imp]
    intro _ s h1 h2; omega
  refine le_antisymm ?_ ?_
  · rw [bootstrapTime_le_iff, bootstrapIter_succ, hL,
      isBootstrapStable_iff.mp (neckStar_isBootstrapStable hk)]
  · rw [le_bootstrapTime_iff]; intro t ht heq
    have hnot : ¬ ((neckInit hk).bootstrapIter (completeGraph (Fin 6)) t).Adj
        (Sum.inl (Sum.inl (modP hk (t + 1)))) (Sum.inr (Sum.inl (modQ hk (t + 1)))) := by
      rw [neckInit_iter_adj hk (Nat.le_of_lt ht)]; rintro ⟨-, hfor⟩; exact hfor t le_rfl ht rfl
    have hyes : ((neckInit hk).bootstrapIter (completeGraph (Fin 6)) (t + 1)).Adj
        (Sum.inl (Sum.inl (modP hk (t + 1)))) (Sum.inr (Sum.inl (modQ hk (t + 1)))) := by
      rw [neckInit_iter_adj hk ht]
      exact ⟨neckDelEdge_adj_star hk ht,
        fun s hts hs hseq ↦ by have := neckDelEdge_inj hk ht hs hseq; omega⟩
    rw [← heq] at hyes; exact hnot hyes

private lemma neckInit_iter_k7_free {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (completeGraph (Fin 7)).Free ((neckInit hk).bootstrapIter (completeGraph (Fin 6)) i) := by
  have hle : (neckInit hk).bootstrapIter (completeGraph (Fin 6)) i ≤ neckStar hk :=
    bootstrapIter_le_of_isBootstrapStable (show neckInit hk ≤ neckStar hk from fun _ _ h ↦ h.1)
      (neckStar_isBootstrapStable hk) i
  rintro ⟨ψ⟩
  exact neckStar_k7_free hk ⟨⟨⟨ψ, fun h ↦ hle (ψ.toHom.map_adj h)⟩, ψ.injective⟩⟩

end NecklaceConstruction

/-! ### 3. Padding, Small Cases, and Main Theorems -/

section MainTheorems

private lemma k6_minDegree_ge_two : 2 ≤ (completeGraph (Fin 6)).minDegree := by
  rw [minDegree_top, Fintype.card_fin]; decide

private lemma k7_free_sum_bot {V U : Type*} {G : SimpleGraph V}
    (hG : (completeGraph (Fin 7)).Free G) :
    (completeGraph (Fin 7)).Free (G ⊕g (⊥ : SimpleGraph U)) := by
  rintro ⟨ψ⟩
  have hleft : ∀ a : Fin 7, ∃ v : V, ψ a = Sum.inl v := fun a ↦ by
    obtain ⟨b, hab⟩ : ∃ b : Fin 7, a ≠ b :=
      if h0 : a = 0 then ⟨1, by subst h0; decide⟩ else ⟨0, h0⟩
    have hadj : (G ⊕g (⊥ : SimpleGraph U)).Adj (ψ a) (ψ b) := ψ.toHom.map_adj hab
    cases h : ψ a with
    | inl v => exact ⟨v, rfl⟩
    | inr u => rw [h] at hadj; cases hb : ψ b <;> rw [hb] at hadj <;> simp at hadj
  choose f hf using hleft
  refine hG ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
  · have hadj : (G ⊕g (⊥ : SimpleGraph U)).Adj (ψ a) (ψ b) := ψ.toHom.map_adj hab
    rwa [hf a, hf b, sum_adj_inl] at hadj
  · apply ψ.injective; change ψ a = ψ b; rw [hf a, hf b]; exact congrArg Sum.inl hab

private lemma k7_free_of_card_lt_seven {V : Type*} [Fintype V] (hcard : Fintype.card V < 7)
    (G : SimpleGraph V) : (completeGraph (Fin 7)).Free G := by
  rintro ⟨ψ⟩; have hle := Fintype.card_le_of_injective ψ ψ.injective
  rw [Fintype.card_fin] at hle; omega

private def k6MinusEdge : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s((0 : Fin 6), 1)
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma bootstrapStep_k6MinusEdge :
    k6MinusEdge.bootstrapStep (completeGraph (Fin 6)) = ⊤ := by
  refine le_antisymm le_top fun u v huv ↦ ?_; rw [bootstrapStep_adj]
  by_cases hs : s(u, v) = s((0 : Fin 6), 1)
  · right; rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, by decide, Function.Embedding.refl _, rfl, rfl, fun x y hxy hne ↦ ⟨hxy, hne⟩⟩
    · exact ⟨1, 0, by decide, Function.Embedding.refl _, rfl, rfl,
        fun x y hxy hne ↦ ⟨hxy, by simpa [Sym2.eq_swap] using hne⟩⟩
  · exact .inl ⟨huv, hs⟩

private lemma k6MinusEdge_bootstrapTime :
    k6MinusEdge.bootstrapTime (completeGraph (Fin 6)) = 1 := by
  have h1 : k6MinusEdge.bootstrapIter (completeGraph (Fin 6)) 1 = ⊤ := by
    rw [bootstrapIter_succ, bootstrapIter_zero, bootstrapStep_k6MinusEdge]
  refine le_antisymm ?_ ?_
  · rw [bootstrapTime_le_iff]; conv_rhs => rw [bootstrapIter_succ, h1, bootstrapStep_top]
    exact h1
  · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, bootstrapTime_eq_zero_iff,
      isBootstrapStable_iff, bootstrapStep_k6MinusEdge]
    intro h; have hadj : (⊤ : SimpleGraph (Fin 6)).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj.2 rfl

private lemma transport_fin_with_padding {V : Type*} [Fintype V] {n : ℕ}
    (hle : Fintype.card V ≤ n) (G₀ : SimpleGraph V)
    (hfree : ∀ i : ℕ, (completeGraph (Fin 7)).Free (G₀.bootstrapIter (completeGraph (Fin 6)) i)) :
    ∃ G : SimpleGraph (Fin n),
      G.bootstrapTime (completeGraph (Fin 6)) = G₀.bootstrapTime (completeGraph (Fin 6)) ∧
        ∀ i : ℕ, (completeGraph (Fin 7)).Free (G.bootstrapIter (completeGraph (Fin 6)) i) := by
  let Gpad : SimpleGraph (V ⊕ Fin (n - Fintype.card V)) := G₀ ⊕g (⊥ : SimpleGraph _)
  have hcard : Fintype.card (V ⊕ Fin (n - Fintype.card V)) = n := by
    simp [Nat.add_sub_of_le hle]
  let e : (V ⊕ Fin (n - Fintype.card V)) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := Gpad.comap e.symm
  let iso : Gpad ≃g G := ⟨e, by simp [G]⟩
  refine ⟨G, ?_, fun i ↦ ?_⟩
  · rw [← iso.bootstrapTime_eq (completeGraph (Fin 6))]
    exact bootstrapTime_sum_bot k6_minDegree_ge_two G₀ _
  · rw [← free_congr_right (iso.bootstrapIter (completeGraph (Fin 6)) i),
      bootstrapIter_sum_bot k6_minDegree_ge_two G₀ _ i]
    exact k7_free_sum_bot (hfree i)

/-- For every `n ≥ 6`, there exists an `n`-vertex graph whose `K_6`-bootstrap running time is at
least `n^2 / 2000` over `ℝ` while every iterate of the `K_6`-bootstrap process stays `K_7`-free. -/
theorem exists_k6_bootstrap_quadratic_k7_free {n : ℕ} (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 2000 ≤ (G.bootstrapTime (completeGraph (Fin 6)) : ℝ) ∧
        ∀ i : ℕ, (completeGraph (Fin 7)).Free (G.bootstrapIter (completeGraph (Fin 6)) i) := by
  by_cases h30 : 30 ≤ n
  · let k : ℕ := (n - 6) / 12; have hk : 2 ≤ k := by omega
    obtain ⟨G, htime, hfree⟩ := transport_fin_with_padding (n := n) (by rw [card_neckV]; omega)
      (neckInit hk) (neckInit_iter_k7_free hk)
    refine ⟨G, ?_, hfree⟩; rw [htime, neckInit_bootstrapTime hk]
    have hnat : n ^ 2 ≤ 2000 * neckL k := by
      have hL1 := neckL_add_one hk
      have h2 : n ^ 2 ≤ (12 * k + 17) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (12 * k + 17) ^ 2 ≤ 2000 * (3 * k * (k + 1) - 1) := by nlinarith
      exact h2.trans h3
    have hreal : (n : ℝ) ^ 2 ≤ 2000 * (neckL k : ℝ) := by exact_mod_cast hnat
    linarith
  · obtain ⟨G, htime, hfree⟩ := transport_fin_with_padding (n := n) (by simpa using hn) k6MinusEdge
      (fun _ ↦ k7_free_of_card_lt_seven (by simp) _)
    refine ⟨G, ?_, hfree⟩; rw [htime, k6MinusEdge_bootstrapTime]
    have hreal : (n : ℝ) ^ 2 ≤ 2000 := by exact_mod_cast (show n ^ 2 ≤ 2000 by nlinarith)
    linarith

/-- For every `n : ℕ`, there exists an `n`-vertex graph whose `K_6`-bootstrap running time is at
least the natural-number quotient `n ^ 2 / 2000` while every iterate stays `K_7`-free. -/
theorem exists_k6_bootstrap_nat_quadratic_k7_free (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      n ^ 2 / 2000 ≤ G.bootstrapTime (completeGraph (Fin 6)) ∧
        ∀ i : ℕ, (completeGraph (Fin 7)).Free (G.bootstrapIter (completeGraph (Fin 6)) i) := by
  by_cases hn : 6 ≤ n
  · obtain ⟨G, hreal, hfree⟩ := exists_k6_bootstrap_quadratic_k7_free hn
    refine ⟨G, ?_, hfree⟩
    have hmul : (n : ℝ) ^ 2 ≤ 2000 * (G.bootstrapTime (completeGraph (Fin 6)) : ℝ) := by linarith
    have hnat : n ^ 2 ≤ 2000 * G.bootstrapTime (completeGraph (Fin 6)) := by exact_mod_cast hmul
    exact Nat.div_le_of_le_mul (by linarith)
  · refine ⟨⊥, ?_, fun _ ↦ k7_free_of_card_lt_seven (by simp; omega) _⟩
    have hzero : n ^ 2 / 2000 = 0 := Nat.div_eq_of_lt (by nlinarith)
    rw [hzero]; exact Nat.zero_le _

/-- Quadratic asymptotic lower bound: `(n : ℝ) ^ 2 = O(maxBootstrapTime (completeGraph (Fin 6)) n)`
as `n → ∞`. -/
theorem isBigO_sq_maxBootstrapTime_k6 :
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop]
      fun n : ℕ ↦ (maxBootstrapTime (completeGraph (Fin 6)) n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2000 (Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩)
  obtain ⟨G, hquad, -⟩ := exists_k6_bootstrap_quadratic_k7_free hn
  have hle : (G.bootstrapTime (completeGraph (Fin 6)) : ℝ) ≤
      (maxBootstrapTime (completeGraph (Fin 6)) n : ℝ) :=
    Nat.cast_le.mpr (bootstrapTime_le_maxBootstrapTime G (completeGraph (Fin 6)))
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-- Sharpness of the `6 ≤ n` hypothesis over `ℝ`: for `1 ≤ n < 6`, every `n`-vertex graph has
`K_6`-bootstrap running time `0`, strictly smaller than `(n : ℝ) ^ 2 / 2000`. -/
theorem not_exists_k6_bootstrap_real_quadratic_of_lt_six {n : ℕ} (h1 : 1 ≤ n) (h6 : n < 6)
    (G : SimpleGraph (Fin n)) :
    G.bootstrapTime (completeGraph (Fin 6)) = 0 ∧
      (G.bootstrapTime (completeGraph (Fin 6)) : ℝ) < (n : ℝ) ^ 2 / 2000 := by
  have hstable : G.IsBootstrapStable (completeGraph (Fin 6)) := by
    rw [isBootstrapStable_iff]; refine le_antisymm ?_ (le_bootstrapStep G _)
    rintro u v (hadj | ⟨-, -, -, φ, -, -, -⟩)
    · exact hadj
    · have hle := Fintype.card_le_of_injective φ φ.injective; simp at hle; omega
  have htime : G.bootstrapTime (completeGraph (Fin 6)) = 0 := bootstrapTime_eq_zero_iff.mpr hstable
  refine ⟨htime, ?_⟩; rw [htime, Nat.cast_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  positivity

/-- Concrete `[Nontrivial]` witness on `Fin 30` realizing `K_6`-bootstrap running time `17` while
every iterate stays `K_7`-free. -/
theorem exists_nontrivial_k6_bootstrap_k7_free_witness :
    Nontrivial (Fin 30) ∧
      ∃ G : SimpleGraph (Fin 30),
        G.bootstrapTime (completeGraph (Fin 6)) = 17 ∧
          ∀ i : ℕ, (completeGraph (Fin 7)).Free (G.bootstrapIter (completeGraph (Fin 6)) i) := by
  have hk : 2 ≤ (2 : ℕ) := le_rfl
  obtain ⟨G, htime, hfree⟩ := transport_fin_with_padding (n := 30) (by rw [card_neckV])
    (neckInit hk) (neckInit_iter_k7_free hk)
  exact ⟨inferInstance, G, by rwa [neckInit_bootstrapTime hk] at htime, hfree⟩

end MainTheorems

end SimpleGraph
