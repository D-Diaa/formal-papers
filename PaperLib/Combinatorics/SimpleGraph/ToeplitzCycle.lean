module

public import PaperLib.Combinatorics.SimpleGraph.ToeplitzGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Two-Generator Toeplitz Graphs and Cycle Decompositions

Cycle isomorphisms and disjoint-union cycle decompositions for two-generator Toeplitz graphs
$T_{a + b}\langle a, b \rangle$ and induced-hole embeddings into $T_n\langle a, b \rangle$ for
$n \ge a + b$ with $b \ne 2a$.

## Main declarations

- `SimpleGraph.cycleGraphIsoToeplitzGraph`: isomorphism
  $C_{a + b} \simeq_g T_{a + b}\langle a, b \rangle$ for coprime $1 \le a < b$.
- `SimpleGraph.toeplitzGraphTwoGenSumIso`: decomposition of $T_{a + b}\langle a, b \rangle$ into
  $\gcd(a, b)$ vertex-disjoint copies of $C_{(a + b)/\gcd(a, b)}$.
- `SimpleGraph.cycleGraphEmbeddingToeplitzGraph`: induced cycle embedding
  $C_{(a + b)/\gcd(a, b)} \hookrightarrow_g T_n\langle a, b \rangle$ of length at least $4$ when
  $b \ne 2a$ and $a + b \le n$.
-/

public section

namespace SimpleGraph

/-- For coprime `1 ≤ a < b`, the cycle graph `cycleGraph (a + b)` is isomorphic to the Toeplitz
graph `toeplitzGraph (a + b) {a, b}` via `x ↦ (x * a) mod (a + b)`. -/
noncomputable def cycleGraphIsoToeplitzGraph (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    cycleGraph (a + b) ≃g toeplitzGraph (a + b) {a, b} := by
  let m : ℕ := a + b
  have hm3 : 3 ≤ m := by omega
  have hcop_m : Nat.Coprime m a := (Nat.coprime_self_add_right.mpr hcop).symm
  let f : Fin m → Fin m := fun x ↦ ⟨(x.1 * a) % m, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hmod : (x.1 * a) % m = (y.1 * a) % m := congrArg Fin.val hxy
    have hdx := Nat.div_add_mod (x.1 * a) m
    have hdy := Nat.div_add_mod (y.1 * a) m
    rcases le_total y.1 x.1 with hyx | hxy_le
    · have hmul_le : y.1 * a ≤ x.1 * a := Nat.mul_le_mul_right a hyx
      have hq_le : (y.1 * a) / m ≤ (x.1 * a) / m := Nat.div_le_div_right hmul_le
      have hdvd : m ∣ (x.1 - y.1) * a := by
        refine ⟨(x.1 * a) / m - (y.1 * a) / m, ?_⟩
        rw [Nat.sub_mul, Nat.mul_sub]
        omega
      have hdvd' : m ∣ x.1 - y.1 := hcop_m.dvd_of_dvd_mul_right hdvd
      have hzero : x.1 - y.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      exact Fin.ext (by omega)
    · have hmul_le : x.1 * a ≤ y.1 * a := Nat.mul_le_mul_right a hxy_le
      have hq_le : (x.1 * a) / m ≤ (y.1 * a) / m := Nat.div_le_div_right hmul_le
      have hdvd : m ∣ (y.1 - x.1) * a := by
        refine ⟨(y.1 * a) / m - (x.1 * a) / m, ?_⟩
        rw [Nat.sub_mul, Nat.mul_sub]
        omega
      have hdvd' : m ∣ y.1 - x.1 := hcop_m.dvd_of_dvd_mul_right hdvd
      have hzero : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      exact Fin.ext (by omega)
  let eqv : Fin m ≃ Fin m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  let next (x : Fin m) : Fin m := ⟨(x.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_adj : ∀ x : Fin m, (toeplitzGraph m {a, b}).Adj (eqv x) (eqv (next x)) := by
    intro x
    have hne_x : x ≠ next x := by
      intro h
      have h1 := congrArg Fin.val h
      simp only [next] at h1
      by_cases hx : x.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hx] at h1; omega
      · have hx_eq : x.1 + 1 = m := by omega
        rw [hx_eq, Nat.mod_self] at h1; omega
    have hne : eqv x ≠ eqv (next x) := eqv.injective.ne hne_x
    have hval_succ : (eqv (next x)).1 = ((eqv x).1 + a) % m := by
      simp only [eqv, Equiv.ofBijective_apply, f, next]
      rw [Nat.mod_mul_mod, Nat.add_mul, one_mul, Nat.mod_add_mod]
    rw [toeplitzGraph_adj]
    refine ⟨hne, ?_⟩
    have hu_lt : (eqv x).1 < m := (eqv x).2
    generalize hu_eq : (eqv x).1 = u at hval_succ hu_lt ⊢
    by_cases hub : u + a < m
    · rw [hval_succ, Nat.mod_eq_of_lt hub]
      left
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    · have hge : m ≤ u + a := Nat.le_of_not_gt hub
      have hsub_lt : u + a - m < m := by omega
      have hmod_sub : (u + a) % m = u + a - m := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      rw [hval_succ, hmod_sub]
      right
      have hm_eq : m = a + b := rfl
      rw [hm_eq] at hge hsub_lt hu_lt ⊢
      have hsub : u + a - (a + b) = u - b := by omega
      have hb_le : b ≤ u := by omega
      rw [hsub, Nat.dist_eq_sub_of_le_right (Nat.sub_le u b), Nat.sub_sub_self hb_le]
      exact Set.mem_singleton b
  have hcyc_iff : ∀ x y : Fin m, (cycleGraph m).Adj x y ↔ y = next x ∨ x = next y := by
    intro x y
    rw [cycleGraph_adj']
    have step : ∀ u v : Fin m, (v - u).val = 1 ↔ v = next u := by
      intro u v
      simp only [next, Fin.ext_iff]
      rcases le_or_gt u.1 v.1 with huv | hvu
      · rw [Fin.sub_val_of_le huv]
        by_cases hu : u.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hu]; omega
        · have hu_eq : u.1 + 1 = m := by omega
          rw [hu_eq, Nat.mod_self]; omega
      · rw [Fin.coe_sub_iff_lt.mpr hvu]
        by_cases hu : u.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hu]; omega
        · have hu_eq : u.1 + 1 = m := by omega
          rw [hu_eq, Nat.mod_self]; omega
    rw [step x y, step y x, or_comm]
  refine ⟨eqv, ?_⟩
  intro x y
  change (toeplitzGraph m {a, b}).Adj (eqv x) (eqv y) ↔ (cycleGraph m).Adj x y
  rw [hcyc_iff x y]
  constructor
  · intro hadj
    have hadj' : (toeplitzGraph m {a, b}).Adj (eqv x) (eqv y) := hadj
    set u : ℕ := (eqv x).1
    have hu : u < m := (eqv x).2
    let p₁ : ℕ := if u < b then u + a else u - b
    let p₂ : ℕ := if a ≤ u then u - a else u + b
    have hmem_pair : ∀ w : Fin m, (toeplitzGraph m {a, b}).Adj (eqv x) w →
        w.1 = p₁ ∨ w.1 = p₂ := by
      intro w hw
      rw [toeplitzGraph_adj] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      have hduw : Nat.dist u w.1 = if u ≤ w.1 then w.1 - u else u - w.1 := by
        split_ifs with h
        · exact Nat.dist_eq_sub_of_le h
        · exact Nat.dist_eq_sub_of_le_right (Nat.le_of_not_ge h)
      rw [hduw] at hw
      dsimp only [p₁, p₂]
      rcases hw.2 with hda | hdb
      · split_ifs at hda ⊢ <;> omega
      · split_ifs at hdb ⊢ <;> omega
    let prev : Fin m := ⟨(x.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : next prev = x := by
      ext
      change ((x.1 + (m - 1)) % m + 1) % m = x.1
      by_cases hx0 : x.1 = 0
      · have hm1_lt : m - 1 < m := by omega
        have hm1_add : m - 1 + 1 = m := by omega
        rw [hx0, zero_add, Nat.mod_eq_of_lt hm1_lt, hm1_add, Nat.mod_self]
      · have h1 : x.1 + (m - 1) = (x.1 - 1) + m := by omega
        have hlt1 : x.1 - 1 < m := by omega
        have hx1 : x.1 - 1 + 1 = x.1 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, hx1, Nat.mod_eq_of_lt x.2]
    have hne_sp : (eqv (next x)).1 ≠ (eqv prev).1 := by
      intro heq
      have h1 : next x = prev := eqv.injective (Fin.ext heq)
      have h2 : next (next x) = next prev := congrArg next h1
      rw [hnext_prev] at h2
      have hval := congrArg Fin.val h2
      simp only [next] at hval
      by_cases hx1 : x.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hx1] at hval
        by_cases hx2 : x.1 + 2 < m
        · rw [show x.1 + 1 + 1 = x.1 + 2 by omega, Nat.mod_eq_of_lt hx2] at hval; omega
        · have hx2_eq : x.1 + 2 = m := by omega
          rw [show x.1 + 1 + 1 = m by omega, Nat.mod_self] at hval; omega
      · have hx1_eq : x.1 + 1 = m := by omega
        rw [hx1_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    have hsucc_mem := hmem_pair (eqv (next x)) (hnext_adj x)
    have hpred_mem : (eqv prev).1 = p₁ ∨ (eqv prev).1 = p₂ := by
      have hadj_p : (toeplitzGraph m {a, b}).Adj (eqv x) (eqv prev) := by
        simpa [hnext_prev] using (hnext_adj prev).symm
      exact hmem_pair (eqv prev) hadj_p
    have hy_mem := hmem_pair (eqv y) hadj'
    rcases hy_mem with h | h <;> rcases hsucc_mem with hs | hs <;>
      rcases hpred_mem with hp | hp
    · exact Or.inl (eqv.injective (Fin.ext (h.trans hs.symm)))
    · exact Or.inl (eqv.injective (Fin.ext (h.trans hs.symm)))
    · exact Or.inr
        ((congrArg next (eqv.injective (Fin.ext (h.trans hp.symm)))).trans hnext_prev).symm
    · exact absurd (hs.trans hp.symm) hne_sp
    · exact absurd (hs.trans hp.symm) hne_sp
    · exact Or.inr
        ((congrArg next (eqv.injective (Fin.ext (h.trans hp.symm)))).trans hnext_prev).symm
    · exact Or.inl (eqv.injective (Fin.ext (h.trans hs.symm)))
    · exact Or.inl (eqv.injective (Fin.ext (h.trans hs.symm)))
  · rintro (rfl | rfl)
    · exact hnext_adj x
    · exact (hnext_adj y).symm

/-- For `1 ≤ a < b` with `d = Nat.gcd a b`, `toeplitzGraph (a + b) {a, b}` decomposes into `d`
vertex-disjoint cycles of length `(a + b) / d`. -/
noncomputable def toeplitzGraphTwoGenSumIso (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    toeplitzGraph (a + b) {a, b} ≃g
      disjointUnion (fun _ : Fin (Nat.gcd a b) ↦ cycleGraph ((a + b) / Nat.gcd a b)) := by
  let d : ℕ := Nat.gcd a b
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  let a' : ℕ := a / d
  let b' : ℕ := b / d
  have ha_eq : d * a' = a := Nat.mul_div_cancel' hda
  have hb_eq : d * b' = b := Nat.mul_div_cancel' hdb
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hab' : a' < b' := by nlinarith
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd
  have hset : (d * ·) '' ({a', b'} : Set ℕ) = ({a, b} : Set ℕ) := by
    ext x
    simp [ha_eq, hb_eq, eq_comm]
  have hab_sum : a + b = d * (a' + b') := by rw [mul_add, ha_eq, hb_eq]
  have hn_div : ∀ r : Fin d, ((a + b) + d - 1 - r.1) / d = a' + b' := fun r ↦ by
    have hr : r.1 < d := r.2
    have hlt1 : (a + b) + d - 1 - r.1 = (d - 1 - r.1) + (a' + b') * d := by
      rw [hab_sum, Nat.mul_comm d (a' + b')]
      omega
    rw [hlt1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
  have hab_div : (a + b) / d = a' + b' := by
    rw [hab_sum, Nat.mul_div_cancel_left _ hd]
  let isoMul := toeplitzGraphMulIso (a + b) d hd {a', b'}
  rw [hset] at isoMul
  let cycIso := (cycleGraphIsoToeplitzGraph a' b' ha' hab' hcop).symm
  let castT : ∀ {m n : ℕ}, m = n → toeplitzGraph m {a', b'} ≃g toeplitzGraph n {a', b'} :=
    fun h ↦
      { toEquiv := Equiv.cast (congrArg Fin h)
        map_rel_iff' := by subst h; simp }
  let castC : ∀ {m n : ℕ}, m = n → cycleGraph m ≃g cycleGraph n :=
    fun h ↦
      { toEquiv := Equiv.cast (congrArg Fin h)
        map_rel_iff' := by subst h; simp }
  let fiberIso : ∀ r : Fin d,
      toeplitzGraph (((a + b) + d - 1 - r.1) / d) {a', b'} ≃g cycleGraph ((a + b) / d) :=
    fun r ↦ ((castT (hn_div r)).trans cycIso).trans (castC hab_div.symm)
  refine isoMul.trans
    { toEquiv := Equiv.sigmaCongrRight fun r ↦ (fiberIso r).toEquiv
      map_rel_iff' := by
        rintro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
        simp only [Equiv.sigmaCongrRight_apply]
        by_cases hrr : r₁ = r₂
        · subst hrr
          rw [disjointUnion_adj_mk_mk, disjointUnion_adj_mk_mk]
          exact (fiberIso r₁).map_rel_iff
        · simp [disjointUnion_adj, hrr] }

/-- If `1 ≤ a < b`, `b ≠ 2 * a`, and `a + b ≤ n`, then `(a + b) / Nat.gcd a b ≥ 4` and
`toeplitzGraph n {a, b}` contains an induced cycle of length `(a + b) / Nat.gcd a b`. -/
theorem cycleGraphEmbeddingToeplitzGraph {n a b : ℕ} (ha : 0 < a) (hab : a < b) (h2a : b ≠ 2 * a)
    (hn : a + b ≤ n) :
    4 ≤ (a + b) / Nat.gcd a b ∧
      Nonempty (cycleGraph ((a + b) / Nat.gcd a b) ↪g toeplitzGraph n {a, b}) := by
  let d : ℕ := Nat.gcd a b
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  let a' : ℕ := a / d
  let b' : ℕ := b / d
  have ha_eq : d * a' = a := Nat.mul_div_cancel' hda
  have hb_eq : d * b' = b := Nat.mul_div_cancel' hdb
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hab' : a' < b' := by nlinarith
  have hab_div : (a + b) / d = a' + b' := by
    have hab_sum : a + b = d * (a' + b') := by rw [mul_add, ha_eq, hb_eq]
    rw [hab_sum, Nat.mul_div_cancel_left _ hd]
  have h4 : 4 ≤ (a + b) / d := by
    rw [hab_div]
    by_contra! hlt
    have ha'1 : a' = 1 := by omega
    have hb'2 : b' = 2 := by omega
    have h2 : b = 2 * a := by
      calc b = d * b' := hb_eq.symm
        _ = d * 2 := by rw [hb'2]
        _ = 2 * (d * 1) := by ring
        _ = 2 * (d * a') := by rw [ha'1]
        _ = 2 * a := by rw [ha_eq]
    exact h2a h2
  refine ⟨h4, ⟨?_⟩⟩
  let iso := (toeplitzGraphTwoGenSumIso a b ha hab).symm
  let r0 : Fin d := ⟨0, hd⟩
  let f1 : Fin ((a + b) / d) ↪ Σ _ : Fin d, Fin ((a + b) / d) :=
    ⟨fun v ↦ ⟨r0, v⟩, fun u v huv ↦ eq_of_heq (Sigma.mk.inj_iff.mp huv).2⟩
  let emb1 : cycleGraph ((a + b) / d) ↪g
      disjointUnion (fun _ : Fin d ↦ cycleGraph ((a + b) / d)) :=
    { toEmbedding := f1
      map_rel_iff' := by
        intro u v
        change (disjointUnion (fun _ : Fin d ↦ cycleGraph ((a + b) / d))).Adj ⟨r0, u⟩ ⟨r0, v⟩ ↔
          (cycleGraph ((a + b) / d)).Adj u v
        rw [disjointUnion_adj]
        simp }
  exact (emb1.trans iso.toEmbedding).trans (toeplitzGraphShiftEmbedding hn {a, b})

end SimpleGraph
