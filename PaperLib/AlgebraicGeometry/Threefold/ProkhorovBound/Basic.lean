module

public import PaperLib.AlgebraicGeometry.Threefold.FanoBasket

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Prime-Order Torsion Baskets and Prokhorov's Fano--Weil Index Bound

Combinatorial reachability elimination for prime-order Weil divisor class torsion baskets,
Prokhorov's sharp Fano--Weil index bound $q_{\mathbb{Q}}(B) \le 4$ whenever
$q_{\mathrm{W}}(B) \neq q_{\mathbb{Q}}(B)$, and scheme-level consequences for polarized projective
threefolds:

1. Prime torsion orders on a Kawamata--Viehweg orbifold $\mathbb{Q}$-Fano basket lie in
   $\{2, 3, 5, 7\}$, with exact non-Cartier index multisets $\{7^3\}$ ($p = 7$) and
   $\{5^4\}$ or $\{5, 5, 10\}$ ($p = 5$).
2. Whenever $q_{\mathbb{Q}}(B) \ge 5$, one has $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}(B)$,
   $\gcd(q_{\mathbb{Q}}(B), r(B)) = 1$, and $\gcd(q_{\mathbb{Q}}(B), |T|) = 1$.
3. On any polarized projective threefold $X$ over $K$, prime torsion orders in $\mathrm{im}(\iota)$
   lie in $\{2, 3, 5, 7\}$ and $q_{\mathbb{Q}}(B) \ge 5$ forces $q_{\mathbb{Q}}(B)$-divisibility
   of $-[K_X]$ in $\mathrm{Cl}(X)$.

## Main declarations

- `OrbifoldFanoBasket.IsKawamataViehweg.addOrderOf_mem_of_prime`,
  `OrbifoldFanoBasket.IsKawamataViehweg.addOrderOf_eq_of_prime`,
  `OrbifoldFanoBasket.IsKawamataViehweg.prime_mem_of_dvd_card`,
  `OrbifoldFanoBasket.IsKawamataViehweg.nonCartierSupport_r_of_addOrderOf_eq_seven`,
  `OrbifoldFanoBasket.IsKawamataViehweg.card_and_r_of_addOrderOf_eq_seven`,
  `OrbifoldFanoBasket.IsKawamataViehweg.nonCartierSupport_r_of_addOrderOf_eq_five`,
  `OrbifoldFanoBasket.IsKawamataViehweg.qQ_le_four_of_fanoWeilIndex_ne`,
  `OrbifoldFanoBasket.IsKawamataViehweg.fanoWeilIndex_eq_qQ_of_five_le`,
  `OrbifoldFanoBasket.IsKawamataViehweg.coprime_qQ_gorensteinIndex_of_five_le`,
  `OrbifoldFanoBasket.IsKawamataViehweg.coprime_qQ_card_of_five_le`.
- `WeilFanoPolarization.IsPolarized.addOrderOf_mem_of_mem_range_of_prime`,
  `WeilFanoPolarization.IsPolarized.exists_qQ_zsmul_eq_neg_canonical_of_five_le`,
  `WeilFanoPolarization.IsPolarized.qQ_le_four_of_not_exists_qQ_zsmul_eq_neg_canonicalClass`.
-/

@[expose] public section
universe u v
namespace AlgebraicGeometry
section CombinatorialReachability
private def validParts : ℕ → ℕ → ℕ → (ℕ → Bool) → List (List ℕ)
  | 0, 0, _, _ => [[]] | 0, _ + 1, _, _ => []
  | fuel + 1, rem, minPart, ok => if rem = 0 then [[]] else
      ((List.range 25).filter fun r ↦ minPart ≤ r && r ≤ rem && ok r).flatMap fun r ↦
        (validParts fuel (rem - r) r ok).map (r :: ·)

private lemma mem_validParts {fuel rem minPart : ℕ} {ok : ℕ → Bool} {L : List ℕ}
    (hmin_pos : 1 ≤ minPart) (hfuel : L.length ≤ fuel) (hsort : List.Pairwise (· ≤ ·) L)
    (hmin : ∀ x ∈ L, minPart ≤ x) (hle24 : ∀ x ∈ L, x ≤ 24) (hok : ∀ x ∈ L, ok x = true)
    (hsum : L.sum = rem) : L ∈ validParts fuel rem minPart ok := by
  induction L generalizing fuel rem minPart with
  | nil => cases fuel <;> simp [validParts, ← hsum]
  | cons a tail ih =>
    rcases fuel with _ | f; · simp at hfuel
    rw [List.sum_cons] at hsum; have ha_min := hmin a List.mem_cons_self
    have ha_24 := hle24 a List.mem_cons_self; have ha_ok := hok a List.mem_cons_self
    rw [validParts, ite_eq_right_iff.mpr (by omega), List.mem_flatMap]
    refine ⟨a, ?_, List.mem_map.mpr ⟨tail, ih (by omega) (by simpa using hfuel)
      (List.pairwise_cons.mp hsort).2 (fun x hx ↦ (List.pairwise_cons.mp hsort).1 x hx)
      (fun x hx ↦ hle24 x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)) (by omega), rfl⟩⟩
    have ha_rem : a ≤ rem := by omega
    rw [List.mem_filter, List.mem_range]; exact ⟨by omega, by simp [ha_min, ha_rem, ha_ok]⟩

private lemma sorted_finset_mem_validParts {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) {rem : ℕ}
    {ok : ℕ → Bool} (hge2 : ∀ x ∈ S, 2 ≤ f x) (hle24 : ∀ x ∈ S, f x ≤ 24)
    (hok : ∀ x ∈ S, ok (f x) = true) (hsum : ∑ x ∈ S, f x = rem) :
    ∃ ks : List (Fin n), ks.Nodup ∧ (∀ x, x ∈ ks ↔ x ∈ S) ∧ (S.val.map f : Multiset ℕ) =
      (ks.map f : Multiset ℕ) ∧ ks.map f ∈ validParts (rem / 2) rem 2 ok := by
  let r : Fin n → Fin n → Prop := fun a b ↦ f a < f b ∨ (f a = f b ∧ a ≤ b)
  let _ : DecidableRel r := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
  have _ : IsTrans (Fin n) r := ⟨fun _ _ _ hab hbc ↦ by dsimp only [r] at *; omega⟩
  have _ : Std.Antisymm r := ⟨fun _ _ hab hba ↦ Fin.ext (by dsimp only [r] at *; omega)⟩
  have _ : Std.Total r := ⟨fun _ _ ↦ by dsimp only [r]; omega⟩
  let ks := S.sort r; have hmem : ∀ x, x ∈ ks ↔ x ∈ S := fun _ ↦ S.mem_sort r
  have hsort : List.Pairwise (· ≤ ·) (ks.map f) :=
    List.pairwise_map.mpr ((S.pairwise_sort r).imp fun h ↦ by dsimp only [r] at h; omega)
  have hcoe : (S.val.map f : Multiset ℕ) = (ks.map f : Multiset ℕ) := by
    rw [← Multiset.map_coe, S.sort_eq r]
  have hlsum : (ks.map f).sum = rem := by
    rw [← Multiset.sum_coe, ← hcoe, ← Finset.sum_eq_multiset_sum, hsum]
  have hlen : 2 * (ks.map f).length ≤ (ks.map f).sum := by
    simpa [mul_comm] using (List.sum_le_sum fun x hx ↦ hge2 x ((hmem x).mp hx) :
      (ks.map fun _ ↦ 2).sum ≤ _)
  refine ⟨ks, S.sort_nodup r, hmem, hcoe, mem_validParts (by decide) (by omega) hsort ?_ ?_ ?_
    hlsum⟩ <;> (intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩)
  exacts [hge2 a ((hmem a).mp ha), hle24 a ((hmem a).mp ha), hok a ((hmem a).mp ha)]

private def dedupInt : List ℤ → List ℤ :=
  let rec ins (x : ℤ) : List ℤ → List ℤ
    | [] => [x]
    | y :: ys => match compare x y with
      | .lt => x :: y :: ys | .eq => y :: ys | .gt => y :: ins x ys
  List.foldl (fun acc x ↦ ins x acc) []

private lemma mem_dedupInt_ins (x a : ℤ) : ∀ l : List ℤ, a ∈ dedupInt.ins x l ↔ a = x ∨ a ∈ l
  | [] => by simp [dedupInt.ins]
  | y :: ys => by
    rw [dedupInt.ins]; cases h : compare x y
    exacts [by rw [List.mem_cons, List.mem_cons],
      by obtain rfl := compare_eq_iff_eq.mp h; rw [List.mem_cons]; tauto,
      by rw [List.mem_cons, mem_dedupInt_ins x a ys, List.mem_cons]; tauto]

private lemma mem_dedupInt {a : ℤ} {l : List ℤ} : a ∈ l → a ∈ dedupInt l := by
  suffices ∀ acc : List ℤ, (a ∈ acc ∨ a ∈ l) → a ∈ l.foldl (fun acc x ↦ dedupInt.ins x acc) acc from
    fun h ↦ this [] (Or.inr h)
  induction l with
  | nil => intro acc h; simpa using h
  | cons x xs ih =>
    intro acc h; refine ih (dedupInt.ins x acc) ?_; rw [mem_dedupInt_ins]
    rw [List.mem_cons] at h; tauto

private def addStep (acc vals : List ℤ) : List ℤ := dedupInt (acc.flatMap fun x ↦ vals.map (x + ·))

private def sumReach (sets : List (List ℤ)) : List ℤ := sets.foldl addStep [0]

private lemma sum_mem_sumReach {sets : List (List ℤ)} {xs : List ℤ}
    (hfor : List.Forall₂ (· ∈ ·) xs sets) : xs.sum ∈ sumReach sets := by
  change xs.sum ∈ sets.foldl addStep [0]
  suffices ∀ acc : List ℤ, ∀ a ∈ acc, a + xs.sum ∈ sets.foldl addStep acc by
    simpa using this [0] 0 (List.mem_singleton_self 0)
  induction hfor with
  | nil => intro acc a ha; simpa using ha
  | @cons x s xs sets hx _ ih =>
    intro acc a ha; simp only [List.sum_cons, List.foldl_cons, ← add_assoc]
    exact ih (addStep acc s) (a + x)
      (mem_dedupInt (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨x, hx, rfl⟩⟩))

private lemma forall₂_take_drop : ∀ (n : ℕ) {xs : List ℤ} {sets : List (List ℤ)},
    List.Forall₂ (· ∈ ·) xs sets → List.Forall₂ (· ∈ ·) (xs.take n) (sets.take n) ∧
      List.Forall₂ (· ∈ ·) (xs.drop n) (sets.drop n)
  | 0, _, _, h => ⟨List.Forall₂.nil, h⟩
  | _ + 1, _, _, List.Forall₂.nil => ⟨List.Forall₂.nil, List.Forall₂.nil⟩
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons hx htail =>
      let ⟨ht, hd⟩ := forall₂_take_drop n htail; ⟨List.Forall₂.cons hx ht, hd⟩

private def sumDisjointAt (mid : ℕ) (sets : List (List ℤ)) (goal : ℤ) : Bool :=
  (sumReach (sets.take mid)).all fun x ↦ (sumReach (sets.drop mid)).all fun y ↦ !(x + y == goal)

private lemma not_sum_eq_of_sumDisjointAt {mid : ℕ} {sets : List (List ℤ)} {xs : List ℤ}
    {goal : ℤ} (hfor : List.Forall₂ (· ∈ ·) xs sets) (hdisj : sumDisjointAt mid sets goal = true) :
    xs.sum ≠ goal := fun hsum ↦ by
  obtain ⟨ht, hd⟩ := forall₂_take_drop mid hfor
  have hsplit : (xs.take mid).sum + (xs.drop mid).sum = goal := by
    rw [← List.sum_append, List.take_append_drop, hsum]
  simp only [sumDisjointAt, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hdisj
  exact hdisj _ (sum_mem_sumReach ht) _ (sum_mem_sumReach hd) hsplit

private lemma foldr_lcm_eq (rs : List ℕ) : rs.foldr Nat.lcm 1 = (rs : Multiset ℕ).lcm := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.foldr_cons, ih]; exact (Multiset.lcm_cons r rs).symm

private lemma sum_map_sum_map {α β : Type*} (qs : List α) (ks : List β) (f : α → β → ℤ) :
    (qs.map fun q ↦ (ks.map fun k ↦ f q k).sum).sum =
      (ks.map fun k ↦ (qs.map fun q ↦ f q k).sum).sum := by
  induction qs with
  | nil => simp
  | cons q tail ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

private lemma scaledWeilCorrection_eq_normalized (Q : ReidBasketPoint) (hQ : Q.IsWellFormed) :
    ∃ b ∈ (List.range (Q.r / 2 + 1)).filter (fun b ↦ decide (1 ≤ b) && (Nat.gcd Q.r b == 1)),
      ∀ i : ℤ, Q.scaledWeilCorrection i = (⟨Q.r, b⟩ : ReidBasketPoint).scaledWeilCorrection i := by
  suffices ∃ b ∈ (List.range (Q.r / 2 + 1)).filter (fun b ↦ decide (1 ≤ b) && (Nat.gcd Q.r b == 1)),
      ∀ i : ℤ, Q.weilCorrection i = (⟨Q.r, b⟩ : ReidBasketPoint).weilCorrection i by
    obtain ⟨b, hb, heq⟩ := this; refine ⟨b, hb, fun i ↦ ?_⟩
    have h1 := Q.cast_scaledWeilCorrection hQ.one_le_r i
    have h2 := (⟨Q.r, b⟩ : ReidBasketPoint).cast_scaledWeilCorrection hQ.one_le_r i
    rw [heq i] at h1; exact_mod_cast h1.trans h2.symm
  by_cases hle : Q.b ≤ Q.r / 2
  · refine ⟨Q.b, ?_, fun _ ↦ rfl⟩; rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, by simp [hQ.b_pos, hQ.coprime_r_b.gcd_eq_one]⟩
  · refine ⟨Q.r - Q.b, ?_, fun i ↦ (hQ.weilCorrection_sub_b i).symm⟩
    have hcop' := (Nat.coprime_self_sub_right hQ.b_lt_r.le).mpr hQ.coprime_r_b
    rw [List.mem_filter, List.mem_range]; have hlt := hQ.b_lt_r
    exact ⟨by omega, by simp [show 1 ≤ Q.r - Q.b by omega, hcop'.gcd_eq_one]⟩

private lemma twelve_mul_lcm_weilCorrection {Q : ReidBasketPoint} (hr : 1 ≤ Q.r) {L : ℕ}
    (hdvd : Q.r ∣ L) (i : ℤ) : 12 * (L : ℚ) * Q.weilCorrection i =
      ((((L / Q.r : ℕ) : ℤ) * Q.scaledWeilCorrection i : ℤ) : ℚ) := by
  have hL : (L : ℚ) = ((L / Q.r : ℕ) : ℚ) * (Q.r : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  rw [Int.cast_mul, Int.cast_natCast, Q.cast_scaledWeilCorrection hr i, hL]; ring

private def invMod (c p : ℕ) : ℕ := ((List.range p).find? fun x ↦ (x * c) % p == 1).getD 0

private lemma invMod_spec {c p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime c p) :
    1 ≤ invMod c p ∧ invMod c p < p ∧ (invMod c p * c) % p = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab c p; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let x : ℕ := ((c.gcdA p) % (p : ℤ)).toNat; have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hxz : (x : ℤ) = (c.gcdA p) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
  have hx_mod : (x * c) % p = 1 := by
    have hzmod : ((x * c : ℕ) : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      have h1 : (x : ℤ) ≡ c.gcdA p [ZMOD (p : ℤ)] := hxz ▸ Int.mod_modEq _ _
      exact_mod_cast (h1.mul_right (c : ℤ)).trans
        (Int.modEq_iff_dvd.mpr ⟨c.gcdB p, by linarith⟩ : c.gcdA p * (c : ℤ) ≡ 1 [ZMOD (p : ℤ)])
    have hnmod : x * c ≡ 1 [MOD p] := Int.natCast_modEq_iff.mp hzmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hnmod
  have hx_lt : x < p := by
    have := Int.emod_lt_of_pos (c.gcdA p) hpz; have := Int.emod_nonneg (c.gcdA p) hpz.ne'; omega
  have hfind : ∃ y, ((List.range p).find? fun z ↦ (z * c) % p == 1) = some y := by
    by_contra hnone; push Not at hnone
    have hall := Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦ hnone y hy
    have hf := List.find?_eq_none.mp hall x (List.mem_range.mpr hx_lt); simp [hx_mod] at hf
  obtain ⟨y, hy⟩ := hfind; rw [invMod, hy, Option.getD_some]
  have hy_lt : y < p := List.mem_range.mp (List.mem_of_find?_eq_some hy)
  have hy_mod : (y * c) % p = 1 :=
    beq_iff_eq.mp (List.find?_some (p := fun z ↦ (z * c) % p == 1) hy)
  refine ⟨?_, hy_lt, hy_mod⟩; rcases eq_zero_or_pos y with rfl | hpos
  · rw [zero_mul, Nat.zero_mod] at hy_mod; omega
  · exact hpos

private lemma invMod_eq_of_mod_eq_one {c p x : ℕ} (hp : p.Prime) (hx_lt : x < p)
    (hmod : (x * c) % p = 1) : invMod c p = x := by
  have hcop : Nat.Coprime c p := (Nat.coprime_of_dvd' fun q _ hqp hqc ↦ by
    rw [← hmod]; exact (Nat.dvd_mod_iff hqp).mpr (dvd_mul_of_dvd_right hqc x)).symm
  obtain ⟨_, hy_lt, hy_mod⟩ := invMod_spec hp hcop
  have hmeq : invMod c p ≡ x [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime hcop.symm (hy_mod.trans hmod.symm)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx_lt] at hmeq

private def singleSetReach (partB : Bool) (p w r L : ℕ) (queries : List (ℕ × ℕ × ℤ)) : List ℤ :=
  let ck := r / p ^ w; let stepT := p ^ (w - 1) * ck
  let bs := (List.range (r / 2 + 1)).filter fun b ↦ decide (1 ≤ b) && (Nat.gcd r b == 1)
  let vs := if partB then [invMod ck p] else (List.range p).filter (fun v ↦ decide (1 ≤ v))
  let as := if queries.any (fun q ↦ decide (0 < q.1)) then List.range r else [0]
  dedupInt (bs.flatMap fun b ↦ let Q : ReidBasketPoint := ⟨r, b⟩
    vs.flatMap fun v ↦ as.map fun ak ↦ (queries.map fun ⟨n, j, wt⟩ ↦
      let liftJT : ℤ := (((j * v) % p * stepT : ℕ) : ℤ)
      wt * (if n == 0 then ((L / r : ℕ) : ℤ) * Q.scaledWeilCorrection liftJT
        else ((L / r : ℕ) : ℤ) * (Q.scaledWeilCorrection (-(n : ℤ) * (ak : ℤ) + liftJT) -
          Q.scaledWeilCorrection (-(n : ℤ) * (ak : ℤ))))).sum)

private def checkReach (partB : Bool) (p w : ℕ) (rs : List ℕ) (queries : List (ℕ × ℕ × ℤ)) : Bool :=
  let L := rs.foldr Nat.lcm 1
  sumDisjointAt ((rs.length + 1) / 2) (rs.map fun r ↦ singleSetReach partB p w r L queries)
    ((queries.map fun ⟨n, _, wt⟩ ↦ if n == 0 then wt * (-12 * (L : ℤ)) else 0).sum)

private def okPart (partB : Bool) (p0 w0 r : ℕ) : Bool :=
  (r % p0 ^ w0 == 0) && (!partB || (Nat.gcd (r / p0 ^ w0) p0 == 1))

private def reachQueries (partB : Bool) (p w : ℕ) (rs : List ℕ) : List (ℕ × ℕ × ℤ) :=
  if !partB then match p with
    | 11 => [(0, 1, 1), (0, 2, 1), (0, 3, 6), (0, 4, 3)]
    | 7 => [(0, 1, 1), (0, 2, 2), (0, 3, 3)] | _ => [(0, 1, 1), (0, 2, 4), (0, 3, 6)]
  else match p, w, rs with
    | 7, _, _ => [(0, 1, 1), (0, 2, 1), (0, 3, 1)]
    | 5, _, [5, 5, 10] => [(1, 1, 1), (1, 2, 2), (1, 3, 4), (1, 4, 20)]
    | 5, _, _ => [(0, 1, 1), (0, 3, 5)]
    | 3, 1, [3, 3, 12] => [(1, 1, 1), (1, 2, 1), (2, 1, 2), (2, 2, 1), (3, 1, 6)]
    | 3, 1, _ => [(0, 1, 1), (3, 1, 3)] | 3, _, _ => [(0, 1, 1), (1, 1, 1), (2, 1, 1), (3, 1, 6)]
    | _, 1, _ => [(1, 1, 1), (2, 1, 2), (3, 1, 1), (4, 1, 4), (5, 1, 5)]
    | _, 2, _ => [(1, 1, 1), (2, 1, 1), (3, 1, 2), (4, 1, 3), (5, 1, 9)]
    | _, 3, _ => [(2, 1, 1), (4, 1, 3)] | _, _, _ => [(1, 1, 1), (2, 1, 5)]

private def skipSixTen (rs : List ℕ) : Bool := rs == [6, 10]

private def checkAllParts (partB : Bool) (p w N0 rem : ℕ) (skip : List ℕ → Bool) : Bool :=
  (validParts (rem / 2) rem 2 (okPart partB p w)).all fun rs ↦ skip rs ||
    let qs := reachQueries partB p w rs
    (qs.all fun q ↦ decide (q.1 ≤ N0 ∧ 1 ≤ q.2.1 ∧ q.2.1 < p)) && checkReach partB p w rs qs

private lemma checkAllParts_verified :
    checkAllParts false 11 1 0 22 (fun _ ↦ false) = true ∧
    checkAllParts false 7 1 0 21 (fun rs ↦ rs == [7, 7, 7]) = true ∧
    checkAllParts false 5 1 0 20 (fun rs ↦ rs == [5, 5, 5, 5] || rs == [5, 5, 10]) = true ∧
    checkAllParts true 7 1 0 21 (fun _ ↦ false) = true ∧
    checkAllParts true 5 1 1 20 (fun _ ↦ false) = true ∧
    checkAllParts true 3 1 3 18 (fun _ ↦ false) = true ∧
    checkAllParts true 3 2 3 18 (fun _ ↦ false) = true ∧
    checkAllParts true 2 1 5 16 skipSixTen = true ∧
    checkAllParts true 2 2 5 16 (fun _ ↦ false) = true ∧
    checkAllParts true 2 3 5 16 (fun _ ↦ false) = true ∧
    checkAllParts true 2 4 5 16 (fun _ ↦ false) = true ∧
    checkReach true 2 1 [6, 10] [(2, 1, 1), (5, 1, 2), (7, 1, 4)] = true := by decide
end CombinatorialReachability

section PrimeTorsionAndProkhorovBound
namespace OrbifoldFanoBasket.IsKawamataViehweg
private lemma sum_nonCartierSupport_eq_list_sum {T : Type*} [AddCommGroup T] {R : Type*}
    [AddCommMonoid R] (B : OrbifoldFanoBasket T) (t : T) {ks : List (Fin B.s)} (hnodup : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ k ∈ B.nonCartierSupport t) (f : Fin B.s → R) :
    ∑ k ∈ B.nonCartierSupport t, f k = (ks.map f).sum := by
  classical rw [← List.sum_toFinset f hnodup]
  exact Finset.sum_congr (by ext k; simp [hmem]) fun _ _ ↦ rfl

private lemma addOrderOf_nsmul_eq_of_prime {T : Type*} [AddCommGroup T] {t : T} {p u : ℕ}
    (hp : p.Prime) (ht : addOrderOf t = p) (hu1 : 1 ≤ u) (hup : u < p) : addOrderOf (u • t) = p :=
  by
  have hpt : p • (u • t) = 0 := by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← ht, addOrderOf_nsmul_eq_zero, smul_zero]
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hpt) with h1 | heq
  · exfalso; have h0 : u • t = 0 := by
      have := addOrderOf_nsmul_eq_zero (u • t); rwa [h1, one_nsmul] at this
    exact Nat.not_lt.mpr (Nat.le_of_dvd hu1 (ht ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)) hup
  · exact heq
section SharedReachabilityBridge
variable {T : Type*} [AddCommGroup T] {B : OrbifoldFanoBasket T} (hB : B.IsKawamataViehweg)
private def reachTerm (B : OrbifoldFanoBasket T) (L : ℕ) (t : T) (q : ℕ × ℕ × ℤ) (k : Fin B.s) :
    ℤ :=
  let (n, j, wt) := q; let liftJT : ℤ := (B.localLift k (j • t) : ℤ)
  wt * (if n == 0 then ((L / (B.basket k).r : ℕ) : ℤ) * (B.basket k).scaledWeilCorrection liftJT
    else ((L / (B.basket k).r : ℕ) : ℤ) *
      ((B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k + liftJT) -
        (B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k)))
include hB
private lemma sum_weilCorrection_nsmul_eq_neg_one {t : T} {u : ℕ} (hu1 : 1 ≤ u)
    (hup : u < addOrderOf t) :
    ∑ k ∈ B.nonCartierSupport t, (B.basket k).weilCorrection (B.localLift k (u • t) : ℤ) = -1 := by
  have hut_ne : u • t ≠ 0 := fun h0 ↦
    Nat.not_lt.mpr (Nat.le_of_dvd hu1 (addOrderOf_dvd_of_nsmul_eq_zero h0)) hup
  have hchi := hB.eulerChar_zero_of_ne_zero hut_ne; rw [B.eulerChar_zero_left] at hchi
  have hsup := Finset.sum_subset (B.nonCartierSupport_nsmul_subset u t)
    (f := fun k ↦ (B.basket k).weilCorrection (B.localLift k (u • t) : ℤ)) fun k _ hnot ↦ by
      rw [B.localLift_eq_zero_of_not_mem_nonCartierSupport hnot, Nat.cast_zero,
        ReidBasketPoint.weilCorrection_zero]
  linarith

private lemma sum_weilCorrection_diff_neg_eq_zero {t : T} {n : ℕ} (hn1 : 1 ≤ n) (hnq : n < B.qQ)
    (u : ℕ) : ∑ k ∈ B.nonCartierSupport t,
      ((B.basket k).weilCorrection (-(n : ℤ) * B.a k + (B.localLift k (u • t) : ℤ)) -
        (B.basket k).weilCorrection (-(n : ℤ) * B.a k)) = 0 := by
  have hsub := B.eulerChar_sub_eulerChar_zero (-(n : ℤ)) (u • t)
  rw [hB.eulerChar_neg_of_lt_qQ hn1 hnq (u • t), hB.eulerChar_neg_of_lt_qQ hn1 hnq 0,
    sub_self] at hsub
  refine (Eq.trans ?_ (Finset.sum_subset (B.nonCartierSupport_nsmul_subset u t) fun k _ hnot ↦ by
    rw [B.localResidue_def, B.localLift_eq_zero_of_not_mem_nonCartierSupport hnot, Nat.cast_zero,
      add_zero, sub_self]).symm).trans hsub.symm
  exact Finset.sum_congr rfl fun k _ ↦ by rw [B.localResidue_def]

private lemma list_scaled_weilCorrection_sum (wt : ℤ) (L : ℕ) (f : Fin B.s → ℤ)
    (l : List (Fin B.s)) (hd : ∀ k ∈ l, (B.basket k).r ∣ L) :
    (wt : ℚ) * (12 * (L : ℚ) * (l.map fun k ↦ (B.basket k).weilCorrection (f k)).sum) =
      (((l.map fun k ↦ wt * (((L / (B.basket k).r : ℕ) : ℤ) *
        (B.basket k).scaledWeilCorrection (f k))).sum : ℤ) : ℚ) := by
  induction l with
  | nil => simp
  | cons a as ihl =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [mul_add, mul_add, ihl (fun k hk ↦ hd k (List.mem_cons_of_mem _ hk)),
      twelve_mul_lcm_weilCorrection (hB.isWellFormed_basket a).one_le_r (hd a List.mem_cons_self)]
    push_cast; ring

private lemma eliminate_reach {partB : Bool} {p w : ℕ} {t : T} (ht_ord : addOrderOf t = p)
    (hv_spec : ∀ k ∈ B.nonCartierSupport t, ∃ v : ℕ,
      v ∈ (if partB then [invMod ((B.basket k).r / p ^ w) p]
        else (List.range p).filter (fun z ↦ decide (1 ≤ z))) ∧
      ∀ j : ℕ, B.localLift k (j • t) =
        ((j * v) % p) * (p ^ (w - 1) * ((B.basket k).r / p ^ w)))
    {ks : List (Fin B.s)} (hnodup : ks.Nodup) (hmem_ks : ∀ k, k ∈ ks ↔ k ∈ B.nonCartierSupport t)
    {rs : List ℕ} (hmap_rs : ks.map (fun k ↦ (B.basket k).r) = rs)
    (queries : List (ℕ × ℕ × ℤ)) (hq_bounds : ∀ q ∈ queries, q.1 < B.qQ ∧ 1 ≤ q.2.1 ∧ q.2.1 < p)
    (hcheck : checkReach partB p w rs queries = true) : False := by
  let L := rs.foldr Nat.lcm 1
  have hk_dvd_L : ∀ k ∈ ks, (B.basket k).r ∣ L := fun k hk ↦ by
    dsimp only [L]; rw [foldr_lcm_eq]
    exact Multiset.dvd_lcm (Multiset.mem_coe.mpr (hmap_rs ▸ List.mem_map_of_mem hk))
  have hsum_eq : (ks.map fun k ↦ (queries.map fun q ↦ reachTerm B L t q k).sum).sum =
      (queries.map fun ⟨n, _, wt⟩ ↦ if n == 0 then wt * (-12 * (L : ℤ)) else 0).sum := by
    rw [← sum_map_sum_map]
    refine congrArg List.sum (List.map_congr_left fun ⟨n, j, wt⟩ hq ↦ ?_); dsimp only [reachTerm]
    obtain ⟨hn_lt, hj1, hjp⟩ := hq_bounds (n, j, wt) hq; dsimp only at hn_lt hj1 hjp
    rcases eq_zero_or_pos n with rfl | hn_pos
    · simp only [beq_self_eq_true, ↓reduceIte]
      have hq_sum := hB.sum_weilCorrection_nsmul_eq_neg_one (t := t) hj1 (ht_ord ▸ hjp)
      rw [sum_nonCartierSupport_eq_list_sum B t hnodup hmem_ks] at hq_sum
      have hmul_q := congrArg (fun z : ℚ ↦ (wt : ℚ) * (12 * (L : ℚ) * z)) hq_sum
      rw [hB.list_scaled_weilCorrection_sum wt L _ ks hk_dvd_L,
        show (wt : ℚ) * (12 * (L : ℚ) * (-1 : ℚ)) = ((wt * (-12 * (L : ℤ)) : ℤ) : ℚ) by
          push_cast; ring] at hmul_q
      exact_mod_cast hmul_q
    · simp only [beq_false_of_ne hn_pos.ne', Bool.false_eq_true, ↓reduceIte]
      have hq_diff := hB.sum_weilCorrection_diff_neg_eq_zero (t := t) hn_pos hn_lt j
      rw [sum_nonCartierSupport_eq_list_sum B t hnodup hmem_ks] at hq_diff
      have hmul_q := congrArg (fun z : ℚ ↦ (wt : ℚ) * (12 * (L : ℚ) * z)) hq_diff
      have hsub_gen : ∀ {R : Type} [CommRing R] (l : List (Fin B.s)) (f1 f2 : Fin B.s → R),
          (l.map fun k ↦ f1 k - f2 k).sum = (l.map f1).sum - (l.map f2).sum := fun l f1 f2 ↦ by
        induction l with
        | nil => simp
        | cons _ _ iha => simp only [List.map_cons, List.sum_cons, iha]; ring
      have h1 := hB.list_scaled_weilCorrection_sum wt L
        (fun k ↦ -(n : ℤ) * B.a k + (B.localLift k (j • t) : ℤ)) ks hk_dvd_L
      have h2 := hB.list_scaled_weilCorrection_sum wt L (fun k ↦ -(n : ℤ) * B.a k) ks hk_dvd_L
      have hsub_z : (ks.map fun k ↦ wt * (((L / (B.basket k).r : ℕ) : ℤ) *
          ((B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k + (B.localLift k (j • t) : ℤ)) -
            (B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k)))).sum =
          (ks.map fun k ↦ wt * (((L / (B.basket k).r : ℕ) : ℤ) *
            (B.basket k).scaledWeilCorrection
              (-(n : ℤ) * B.a k + (B.localLift k (j • t) : ℤ)))).sum -
          (ks.map fun k ↦ wt * (((L / (B.basket k).r : ℕ) : ℤ) *
            (B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k))).sum := by
        rw [List.map_congr_left (g := fun k ↦ wt * (((L / (B.basket k).r : ℕ) : ℤ) *
          (B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k + (B.localLift k (j • t) : ℤ))) -
          wt * (((L / (B.basket k).r : ℕ) : ℤ) *
            (B.basket k).scaledWeilCorrection (-(n : ℤ) * B.a k))) fun _ _ ↦ by ring]
        exact hsub_gen ks _ _
      rw [hsub_gen ks, mul_sub, mul_sub, h1, h2, ← Int.cast_sub, ← hsub_z, mul_zero,
        mul_zero] at hmul_q
      exact_mod_cast hmul_q
  have hfor : List.Forall₂ (· ∈ ·)
      (ks.map fun k ↦ (queries.map fun q ↦ reachTerm B L t q k).sum)
      (rs.map fun r ↦ singleSetReach partB p w r L queries) := by
    rw [← hmap_rs, List.map_map, List.forall₂_map_right_iff, List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr fun k hk_in ↦ ?_; dsimp only [Function.comp_apply]
    obtain ⟨v, hv_mem, hlift⟩ := hv_spec k ((hmem_ks k).mp hk_in)
    obtain ⟨b, hb_mem, hscaled_eq⟩ :=
      scaledWeilCorrection_eq_normalized (B.basket k) (hB.isWellFormed_basket k)
    have hr_pos_z : (0 : ℤ) < ((B.basket k).r : ℤ) := by exact_mod_cast hB.r_pos k
    let ak_mod : ℕ := if queries.any (fun q ↦ decide (0 < q.1)) then
        (B.a k % ((B.basket k).r : ℤ)).toNat else 0
    have hak_mem : ak_mod ∈ (if queries.any (fun q ↦ decide (0 < q.1)) then
        List.range (B.basket k).r else [0]) := by
      dsimp only [ak_mod]; split_ifs
      · rw [List.mem_range]
        have := Int.emod_lt_of_pos (B.a k) hr_pos_z; have := Int.emod_nonneg (B.a k) hr_pos_z.ne'
        omega
      · exact List.mem_singleton_self 0
    refine mem_dedupInt (List.mem_flatMap.mpr ⟨b, hb_mem, List.mem_flatMap.mpr ⟨v, hv_mem,
      List.mem_map.mpr ⟨ak_mod, hak_mem, ?_⟩⟩⟩)
    refine congrArg List.sum (List.map_congr_left fun ⟨n, j, wt⟩ hq ↦ ?_)
    dsimp only [reachTerm]; rw [hlift j]
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]; rw [hscaled_eq]
    · have hbn : (n == 0) = false := beq_false_of_ne hn0
      have hany_true : queries.any (fun q ↦ decide (0 < q.1)) = true :=
        List.any_eq_true.mpr ⟨(n, j, wt), hq, decide_eq_true (Nat.pos_of_ne_zero hn0)⟩
      have hak_z : (ak_mod : ℤ) = B.a k % ((B.basket k).r : ℤ) := by
        simp only [ak_mod, hany_true, ↓reduceIte]
        exact Int.toNat_of_nonneg (Int.emod_nonneg (B.a k) hr_pos_z.ne')
      have hdiv_ak := (Int.mul_ediv_add_emod (B.a k) ((B.basket k).r : ℤ)).symm
      have hshift : ∀ z : ℤ,
          ({ r := (B.basket k).r, b := b } : ReidBasketPoint).scaledWeilCorrection
            (-(n : ℤ) * B.a k + z) =
          ({ r := (B.basket k).r, b := b } : ReidBasketPoint).scaledWeilCorrection
            (-(n : ℤ) * (ak_mod : ℤ) + z) := fun z ↦ by
        have hrew : -(n : ℤ) * B.a k + z = (-(n : ℤ) * (ak_mod : ℤ) + z) +
            (-(n : ℤ) * (B.a k / ((B.basket k).r : ℤ))) * ((B.basket k).r : ℤ) := by
          rw [hak_z]; linear_combination -(n : ℤ) * hdiv_ak
        rw [hrew]
        exact ({ r := (B.basket k).r, b := b } : ReidBasketPoint).scaledWeilCorrection_add_mul_r _ _
      have hs0 := hshift 0; rw [add_zero, add_zero] at hs0
      simp only [hbn, Bool.false_eq_true, ↓reduceIte, hscaled_eq]; rw [hshift, hs0]
  exact not_sum_eq_of_sumDisjointAt hfor hcheck hsum_eq

private lemma keep_of_checkAllParts {partB : Bool} {p w N0 rem : ℕ} {skip : List ℕ → Bool}
    {t : T} (ht_ord : addOrderOf t = p) (hp : p.Prime) (hN0 : N0 < B.qQ)
    (hok_r : ∀ k ∈ B.nonCartierSupport t, okPart partB p w (B.basket k).r = true)
    (hv_spec : ∀ k ∈ B.nonCartierSupport t, ∃ v : ℕ,
      v ∈ (if partB then [invMod ((B.basket k).r / p ^ w) p]
        else (List.range p).filter (fun z ↦ decide (1 ≤ z))) ∧
      ∀ j : ℕ, B.localLift k (j • t) =
        ((j * v) % p) * (p ^ (w - 1) * ((B.basket k).r / p ^ w)))
    (hrem : 24 * p / (p + 1) = rem) (hall : checkAllParts partB p w N0 rem skip = true) :
    ∃ ks : List (Fin B.s), ks.Nodup ∧ (∀ k, k ∈ ks ↔ k ∈ B.nonCartierSupport t) ∧
      ((B.nonCartierSupport t).val.map fun k ↦ (B.basket k).r) =
        ((ks.map fun k ↦ (B.basket k).r) : Multiset ℕ) ∧
      skip (ks.map fun k ↦ (B.basket k).r) = true := by
  have hsum_s : ∑ k ∈ B.nonCartierSupport t, (B.basket k).r = rem := by
    have hm := hB.prime_torsion_sum (ht_ord ▸ hp); rw [ht_ord] at hm
    have hdiv := congrArg (· / (p + 1)) hm
    rwa [Nat.mul_div_cancel_left _ (by omega), hrem] at hdiv
  obtain ⟨ks, hnodup, hmem_ks, hcoe, hv⟩ := sorted_finset_mem_validParts (B.nonCartierSupport t)
    (fun k ↦ (B.basket k).r) (fun k _ ↦ hB.two_le_r k) (fun k _ ↦ hB.r_le_twenty_four k) hok_r
    hsum_s
  simp only [checkAllParts, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hall
  rcases hall _ hv with hskip | ⟨hq_bds, hchk⟩
  · exact ⟨ks, hnodup, hmem_ks, hcoe, hskip⟩
  · exfalso; exact hB.eliminate_reach ht_ord hv_spec hnodup hmem_ks rfl _ (fun q hq ↦ by
      obtain ⟨_, h2, h3⟩ := of_decide_eq_true (hq_bds q hq); exact ⟨by omega, h2, h3⟩) hchk

private lemma keep_partA {p : ℕ} {skip : List ℕ → Bool} {t : T} (hp : p.Prime)
    (ht : addOrderOf t = p) (hall : checkAllParts false p 1 0 (24 * p / (p + 1)) skip = true) :
    ∃ rs : List ℕ, ((B.nonCartierSupport t).val.map fun k ↦ (B.basket k).r) = (rs : Multiset ℕ) ∧
      skip rs = true := by
  have hp_ord : (addOrderOf t).Prime := ht ▸ hp
  obtain ⟨ks, _, _, hcoe, hskip⟩ := hB.keep_of_checkAllParts ht hp hB.qQ_pos
    (fun k hk ↦ by
      have hd := ht ▸ dvd_r_of_mem_nonCartierSupport_of_prime hp_ord hk
      simp [okPart, Nat.mod_eq_zero_of_dvd hd])
    (fun k hk ↦ by
      obtain ⟨vk, hvk, _, _, hlift⟩ := hB.exists_localLift_eq_mul_div_of_prime hp_ord hk
      rw [ht, Finset.mem_Ico] at hvk; rw [ht] at hlift
      exact ⟨vk, by simp [hvk.1, hvk.2], fun j ↦ by simpa using hlift j⟩) rfl hall
  exact ⟨ks.map fun k ↦ (B.basket k).r, hcoe, hskip⟩

/-- Prime-order torsion classification (`Finset` form): for every Kawamata--Viehweg orbifold
$\mathbb{Q}$-Fano basket $B$ over $T$ and every $t \in T$ of prime additive order $p$, one has
$p \in \{2, 3, 5, 7\}$. -/
theorem addOrderOf_mem_of_prime {t : T} (hp : (addOrderOf t).Prime) :
    addOrderOf t ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  let p := addOrderOf t; have hdvd24 := hB.add_one_dvd_twenty_four_of_prime hp
  have hle23 : p ≤ 23 := by have := Nat.le_of_dvd (by decide) hdvd24; omega
  have hmod24 : 24 % (p + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd24
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 23 :=
    (by decide : ∀ q ∈ (List.range 24).filter (fun q ↦ decide q.Prime && (24 % (q + 1) == 0)),
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 23) p
      (by rw [List.mem_filter, List.mem_range]; exact ⟨by omega,
        by simp [show Nat.Prime p from hp, hmod24]⟩)
  rcases hp_cases with hp2 | hp3 | hp5 | hp7 | hp11 | hp23
  · simp [p, hp2]
  · simp [p, hp3]
  · simp [p, hp5]
  · simp [p, hp7]
  · obtain ⟨_, _, hs⟩ := hB.keep_partA (by decide) hp11 checkAllParts_verified.1; simp at hs
  · exfalso; have ht23 : addOrderOf t = 23 := hp23
    have hsum23 : ∑ k ∈ B.nonCartierSupport t, (B.basket k).r = 23 := by
      have hm := hB.prime_torsion_sum hp; rw [ht23] at hm; omega
    obtain ⟨k0, hk0⟩ := hB.nonCartierSupport_nonempty_of_prime hp
    have hd23 : 23 ∣ (B.basket k0).r := ht23 ▸ dvd_r_of_mem_nonCartierSupport_of_prime hp hk0
    have hr23 : (B.basket k0).r = 23 := by
      have := Nat.le_of_dvd (hB.r_pos k0) hd23; have := hB.r_le_twenty_four k0; omega
    have hsing : B.nonCartierSupport t = {k0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hk0, fun k hk ↦ by
        by_contra hne; have h2 := hB.two_le_r k
        have hle := Finset.add_le_sum (f := fun i ↦ (B.basket i).r) (fun _ _ ↦ Nat.zero_le _)
          hk0 hk (Ne.symm hne)
        omega⟩
    obtain ⟨v0, _, hcop0, _, hlift0⟩ := hB.exists_localLift_eq_mul_div_of_prime hp hk0
    rw [ht23] at hcop0 hlift0; have hv23 := invMod_spec (p := 23) (by decide) hcop0.symm
    let u0 := invMod v0 23; have hu1 : 1 ≤ u0 := hv23.1
    have hup : u0 < addOrderOf t := ht23 ▸ hv23.2.1; have humod : (u0 * v0) % 23 = 1 := hv23.2.2
    have hchi := hB.sum_weilCorrection_nsmul_eq_neg_one (t := t) hu1 hup
    rw [hsing, Finset.sum_singleton, hlift0 u0, humod, hr23, show 1 * (23 / 23) = 1 by decide,
      Nat.cast_one, ReidBasketPoint.weilCorrection_one_of_two_le (hr23 ▸ by decide),
      ReidBasketPoint.bmWeight_def, hr23] at hchi
    norm_num at hchi

/-- Disjunctive prime-order torsion classification: $p \in \{2, 3, 5, 7\}$. -/
theorem addOrderOf_eq_of_prime {t : T} (hp : (addOrderOf t).Prime) :
    addOrderOf t = 2 ∨ addOrderOf t = 3 ∨ addOrderOf t = 5 ∨ addOrderOf t = 7 := by
  simpa using hB.addOrderOf_mem_of_prime hp

/-- Every prime $p \mid |T|$ on a Kawamata--Viehweg basket lies in $\{2, 3, 5, 7\}$. -/
theorem prime_mem_of_dvd_card {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card T) :
    p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  have := hB.finite_torsion; let _ : Fintype T := Fintype.ofFinite T; have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hdvd; obtain ⟨t, ht⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  exact ht ▸ hB.addOrderOf_mem_of_prime (ht ▸ hp)

/-- Exact non-Cartier index multiset $\{7, 7, 7\}$ for $7$-torsion in a Kawamata--Viehweg basket. -/
theorem nonCartierSupport_r_of_addOrderOf_eq_seven {t : T} (ht : addOrderOf t = 7) :
    (B.nonCartierSupport t).val.map (fun k ↦ (B.basket k).r) = {7, 7, 7} := by
  obtain ⟨rs, hcoe, hskip⟩ := hB.keep_partA (by decide) ht checkAllParts_verified.2.1
  rw [beq_iff_eq] at hskip; rw [hcoe, hskip]; rfl

/-- Explicit cardinality $|S_t| = 3$ and local index $r_k = 7$ ($k \in S_t$) for $7$-torsion. -/
theorem card_and_r_of_addOrderOf_eq_seven {t : T} (ht : addOrderOf t = 7) :
    (B.nonCartierSupport t).card = 3 ∧ ∀ k ∈ B.nonCartierSupport t, (B.basket k).r = 7 := by
  have hm := hB.nonCartierSupport_r_of_addOrderOf_eq_seven ht
  refine ⟨by have hc := congrArg Multiset.card hm; rwa [Multiset.card_map] at hc, fun k hk ↦ ?_⟩
  have hmem : (B.basket k).r ∈ (B.nonCartierSupport t).val.map (fun i ↦ (B.basket i).r) :=
    Multiset.mem_map.mpr ⟨k, hk, rfl⟩
  rw [hm] at hmem; change (B.basket k).r ∈ ([7, 7, 7] : Multiset ℕ) at hmem
  rw [Multiset.mem_coe] at hmem; simpa using hmem

/-- Exact non-Cartier index multiset $\{5, 5, 5, 5\}$ or $\{5, 5, 10\}$ for $5$-torsion. -/
theorem nonCartierSupport_r_of_addOrderOf_eq_five {t : T} (ht : addOrderOf t = 5) :
    (B.nonCartierSupport t).val.map (fun k ↦ (B.basket k).r) = {5, 5, 5, 5} ∨
      (B.nonCartierSupport t).val.map (fun k ↦ (B.basket k).r) = {5, 5, 10} := by
  obtain ⟨rs, hcoe, hskip⟩ := hB.keep_partA (by decide) ht checkAllParts_verified.2.2.1
  simp only [Bool.or_eq_true, beq_iff_eq] at hskip; rcases hskip with rfl | rfl
  exacts [Or.inl (by rw [hcoe]; rfl), Or.inr (by rw [hcoe]; rfl)]

private lemma localLift_M0_mod_prime {p : ℕ} (hp : p.Prime) (hpq : p ∣ B.qQ) {k : Fin B.s}
    (hpr : p ∣ (B.basket k).r) :
    B.localLift k B.M0 % p = 1 ∧ Nat.Coprime p (B.localLift k B.M0) := by
  have hmod_p := (hB.kawamata_modEq k).of_dvd (Int.natCast_dvd_natCast.mpr hpr)
  obtain ⟨q1, hq1⟩ := hpq
  have hlhs : (1 + (B.qQ : ℤ) * B.a k) ≡ 1 [ZMOD (p : ℤ)] := by
    rw [hq1]; push_cast; simpa using (Int.modEq_iff_dvd.mpr ⟨-(q1 : ℤ) * B.a k, by ring⟩ :
      1 + (p : ℤ) * (q1 : ℤ) * B.a k ≡ 1 [ZMOD (p : ℤ)])
  have hnat : 1 ≡ B.localLift k B.M0 [MOD p] := Int.natCast_modEq_iff.mp (hlhs.symm.trans hmod_p)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, eq_comm] at hnat
  exact ⟨hnat, hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    rw [Nat.dvd_iff_mod_eq_zero, hnat] at hd; exact one_ne_zero hd⟩

private lemma r_dvd_addOrderOf_M0_mul_localLift (k : Fin B.s) :
    (B.basket k).r ∣ addOrderOf B.M0 * B.localLift k B.M0 := by
  have hz := B.localLift_nsmul_of_r_pos (hB.r_pos k) (addOrderOf B.M0) B.M0
  rw [addOrderOf_nsmul_eq_zero, B.localLift_zero] at hz; exact Nat.dvd_of_mod_eq_zero hz.symm

private lemma exists_prime_power_torsion_witness {p : ℕ} (hp : p.Prime) (hpq : p ∣ B.qQ)
    (hpd : p ∣ addOrderOf B.M0) :
    let w := (addOrderOf B.M0).factorization p
    1 ≤ w ∧ ∃ t : T, addOrderOf t = p ∧ ∀ k : Fin B.s,
      (k ∈ B.nonCartierSupport t ↔
        p ^ w ∣ (B.basket k).r ∧ Nat.Coprime ((B.basket k).r / p ^ w) p) ∧
      (k ∈ B.nonCartierSupport t → ∀ j : ℕ, B.localLift k (j • t) =
        ((j * invMod ((B.basket k).r / p ^ w) p) % p) *
          (p ^ (w - 1) * ((B.basket k).r / p ^ w))) := by
  classical
  let d := addOrderOf B.M0
  have hd_pos : 0 < d := by
    have := hB.finite_torsion; exact (isOfFinAddOrder_of_finite B.M0).addOrderOf_pos
  let w := d.factorization p
  have hw1 : 1 ≤ w := (hp.dvd_iff_one_le_factorization hd_pos.ne').mp hpd
  let m := ordCompl[p] d; have hd_eq : p ^ w * m = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have hcop_mp : Nat.Coprime m p := (Nat.coprime_ordCompl hp hd_pos.ne').symm
  have hinv_m := invMod_spec hp hcop_mp; let u := invMod m p
  have hu_pos : 1 ≤ u := hinv_m.1; have hu_lt : u < p := hinv_m.2.1
  have hu_mod : (u * m) % p = 1 := hinv_m.2.2; let stepD := p ^ (w - 1) * m
  have hstepD_mul : p * stepD = d := by
    rw [← hd_eq, show p * (p ^ (w - 1) * m) = (p * p ^ (w - 1)) * m by ring,
      ← pow_succ', Nat.sub_add_cancel hw1]
  have hstepD_pos : 0 < stepD := Nat.mul_pos (pow_pos hp.pos _) (Nat.ordCompl_pos p hd_pos.ne')
  let t0 : T := stepD • B.M0
  have ht0_ord : addOrderOf t0 = p := by
    have hpt0 : p • t0 = 0 := by
      change p • (stepD • B.M0) = 0
      rw [← mul_nsmul, mul_comm stepD p, hstepD_mul, addOrderOf_nsmul_eq_zero]
    rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hpt0) with h1 | hp_eq
    · exfalso; have h0 : stepD • B.M0 = 0 := by
        have := addOrderOf_nsmul_eq_zero t0; rwa [h1, one_nsmul] at this
      have hlt : stepD < d := by rw [← hstepD_mul]; exact lt_mul_of_one_lt_left hstepD_pos hp.one_lt
      exact Nat.not_lt.mpr (Nat.le_of_dvd hstepD_pos (addOrderOf_dvd_of_nsmul_eq_zero h0)) hlt
    · exact hp_eq
  let t : T := u • t0
  have ht_ord : addOrderOf t = p := addOrderOf_nsmul_eq_of_prime hp ht0_ord hu_pos hu_lt
  have ht_eq : t = (u * p ^ (w - 1) * m) • B.M0 := by
    dsimp only [t, t0, stepD]; rw [← mul_nsmul]; congr 1; ring
  refine ⟨hw1, t, ht_ord, fun k ↦ ?_⟩
  have hr_pos := hB.r_pos k; have hd_lift := hB.r_dvd_addOrderOf_M0_mul_localLift k
  let vk := (B.basket k).r.factorization p; let ck := ordCompl[p] (B.basket k).r
  have hr_eq : p ^ vk * ck = (B.basket k).r := Nat.ordProj_mul_ordCompl_eq_self (B.basket k).r p
  have hcop_ck : Nat.Coprime ck p := (Nat.coprime_ordCompl hp hr_pos.ne').symm
  have hck_dvd : ck ∣ m * B.localLift k B.M0 := (hcop_ck.pow_right w).dvd_of_dvd_mul_left (by
    rw [← mul_assoc, hd_eq]; exact dvd_trans ⟨p ^ vk, by rw [← hr_eq, mul_comm]⟩ hd_lift)
  have hvk_le_w : vk ≤ w := by
    rcases eq_zero_or_pos vk with _ | hvk_pos
    · omega
    · obtain ⟨_, hcop_l⟩ := hB.localLift_M0_mod_prime hp hpq
        (hr_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p hvk_pos.ne') ck)
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (((hcop_mp.symm.mul_right hcop_l).pow_left vk).dvd_of_dvd_mul_right
          (by rw [← mul_assoc, hd_eq]; exact dvd_trans ⟨ck, hr_eq.symm⟩ hd_lift))
  have hmem_vk : k ∈ B.nonCartierSupport t ↔ vk = w := by
    rw [B.mem_nonCartierSupport_iff, not_iff_comm, ← B.localLift_eq_zero_iff hr_pos t, ht_eq,
      B.localLift_nsmul_of_r_pos hr_pos, ← Nat.dvd_iff_mod_eq_zero]
    refine ⟨fun hne ↦ ?_, fun hdvd_r hvw ↦ ?_⟩
    · have hprod_dvd := mul_dvd_mul (Nat.pow_dvd_pow p (show vk ≤ w - 1 by omega)) hck_dvd
      rw [hr_eq] at hprod_dvd; exact dvd_trans hprod_dvd ⟨u, by ring⟩
    · obtain ⟨_, hcop_l⟩ := hB.localLift_M0_mod_prime hp hpq
        (hr_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) ck)
      have hcop_u : Nat.Coprime p u :=
        hp.coprime_iff_not_dvd.mpr fun hd ↦ Nat.not_lt.mpr (Nat.le_of_dvd hu_pos hd) hu_lt
      have hpw_dvd : p ^ w ∣ p ^ (w - 1) * (u * m * B.localLift k B.M0) :=
        dvd_trans ⟨ck, by rw [← hvw, hr_eq]⟩ (by
          rwa [show p ^ (w - 1) * (u * m * B.localLift k B.M0) =
            u * p ^ (w - 1) * m * B.localLift k B.M0 by ring])
      rw [show p ^ w = p ^ (w - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hw1]] at hpw_dvd
      exact (hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop_u hcop_mp.symm) hcop_l))
        ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (w - 1))).mp hpw_dvd)
  have hdiv_of_vw : vk = w → (B.basket k).r / p ^ w = ck := fun hvw ↦ by
    rw [← hvw, ← hr_eq, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  refine ⟨hmem_vk.trans ⟨fun hvw ↦ ⟨⟨ck, by change (B.basket k).r = p ^ w * ck; rw [← hvw, hr_eq]⟩,
    hdiv_of_vw hvw ▸ hcop_ck⟩,
    fun ⟨hpw_r, _⟩ ↦ by
      have hle_vk : w ≤ vk := (hp.pow_dvd_iff_le_factorization hr_pos.ne').mp hpw_r; omega⟩,
    fun hk j ↦ ?_⟩
  have hvw : vk = w := hmem_vk.mp hk
  change B.localLift k (j • t) =
    j * invMod ((B.basket k).r / p ^ w) p % p * (p ^ (w - 1) * ((B.basket k).r / p ^ w))
  rw [hdiv_of_vw hvw]; obtain ⟨qk, hqk⟩ := hck_dvd
  obtain ⟨hl1, _⟩ := hB.localLift_M0_mod_prime hp hpq
    (by rw [← hr_eq, hvw]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) ck)
  let xk := (u * qk) % p
  have hxk_mod : (xk * ck) % p = 1 := by
    dsimp only [xk]; rw [Nat.mod_mul_mod]
    calc (u * qk * ck) % p = ((u * m) * B.localLift k B.M0) % p := by
          rw [show u * qk * ck = u * (ck * qk) by ring, ← hqk]; ring_nf
      _ = (((u * m) % p) * (B.localLift k B.M0 % p)) % p := Nat.mul_mod _ _ _
      _ = 1 := by rw [hu_mod, hl1]; exact Nat.mod_eq_of_lt hp.one_lt
  rw [invMod_eq_of_mod_eq_one hp (Nat.mod_lt _ hp.pos) hxk_mod, ht_eq, ← mul_nsmul,
    B.localLift_nsmul_of_r_pos hr_pos]
  have hnum : u * p ^ (w - 1) * m * j * B.localLift k B.M0 =
      (p ^ (w - 1) * ck) * (j * (u * qk)) := by
    rw [show u * p ^ (w - 1) * m * j * B.localLift k B.M0 =
      j * u * p ^ (w - 1) * (m * B.localLift k B.M0) by ring, hqk]; ring
  have hden : (B.basket k).r = (p ^ (w - 1) * ck) * p := by
    rw [← hr_eq, hvw, show p ^ w = p ^ (w - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hw1]]
    ring
  rw [hnum, hden, Nat.mul_mod_mul_left, mul_comm (p ^ (w - 1) * ck)]; congr 1
  conv_lhs => rw [Nat.mul_mod]
  conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]

/-- Prokhorov's index bound: for every Kawamata--Viehweg orbifold $\mathbb{Q}$-Fano basket $B$
over $T$, if $q_{\mathrm{W}}(B) \neq q_{\mathbb{Q}}(B)$, then $q_{\mathbb{Q}}(B) \le 4$. -/
theorem qQ_le_four_of_fanoWeilIndex_ne (hne : B.fanoWeilIndex ≠ B.qQ) : B.qQ ≤ 4 := by
  by_contra hgt; have h5 : 5 ≤ B.qQ := by omega
  let d := addOrderOf B.M0
  have hgcd_ne1 : Nat.gcd B.qQ d ≠ 1 := fun hc ↦
    hne (hB.fanoWeilIndex_eq_qQ_iff_coprime_addOrderOf_M0.mpr hc)
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ B.qQ ∧ p ∣ d ∧ (B.qQ = 6 ∧ 3 ∣ d → p = 3) := by
    by_cases h63 : B.qQ = 6 ∧ 3 ∣ d
    · exact ⟨3, by decide, h63.1 ▸ by decide, h63.2, fun _ ↦ rfl⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
      exact ⟨p, hp, dvd_trans hpdvd (Nat.gcd_dvd_left _ _),
        dvd_trans hpdvd (Nat.gcd_dvd_right _ _), fun h ↦ absurd h h63⟩
  obtain ⟨p, hp, hpq, hpd, hp_six⟩ := hex_p
  let w := (addOrderOf B.M0).factorization p
  obtain ⟨hw1_raw, t, ht_ord, hsupp_spec⟩ := hB.exists_prime_power_torsion_witness hp hpq hpd
  have hw1 : 1 ≤ w := hw1_raw
  have hp_mem := hB.addOrderOf_eq_of_prime (ht_ord ▸ hp); rw [ht_ord] at hp_mem
  have hok_r : ∀ k ∈ B.nonCartierSupport t, okPart true p w (B.basket k).r = true := fun k hk ↦ by
    rw [okPart]; obtain ⟨hpw_dvd, hcop_c⟩ := ((hsupp_spec k).1).mp hk
    have hm0 : (B.basket k).r % p ^ w = 0 := Nat.mod_eq_zero_of_dvd hpw_dvd
    have hg1 : ((B.basket k).r / p ^ w).gcd p = 1 := hcop_c.gcd_eq_one; simp [hm0, hg1]
  have hv_spec : ∀ k ∈ B.nonCartierSupport t, ∃ v : ℕ,
      v ∈ (if true then [invMod ((B.basket k).r / p ^ w) p]
        else (List.range p).filter (fun z ↦ decide (1 ≤ z))) ∧
      ∀ j : ℕ, B.localLift k (j • t) =
        ((j * v) % p) * (p ^ (w - 1) * ((B.basket k).r / p ^ w)) :=
    fun k hk ↦ ⟨invMod ((B.basket k).r / p ^ w) p, by simp, (hsupp_spec k).2 hk⟩
  obtain ⟨k_any, hk_any⟩ := hB.nonCartierSupport_nonempty_of_prime (ht_ord ▸ hp)
  have hpw_le_24 : p ^ w ≤ 24 :=
    le_trans (Nat.le_of_dvd (hB.r_pos k_any) (((hsupp_spec k_any).1.mp hk_any).1))
      (hB.r_le_twenty_four k_any)
  have hc_ver := checkAllParts_verified.2.2.2
  have hfalse_of : ∀ {w0 N0 rem : ℕ}, w = w0 → N0 < B.qQ → 24 * p / (p + 1) = rem →
      checkAllParts true p w0 N0 rem (fun _ ↦ false) = true → False := fun hw0 hN0 hrem hall ↦ by
    subst hw0; obtain ⟨_, _, _, _, hs⟩ :=
      hB.keep_of_checkAllParts ht_ord hp hN0 hok_r hv_spec hrem hall
    exact Bool.false_ne_true hs
  have hpow_le : ∀ {e : ℕ}, 24 < p ^ (e + 1) → w ≤ e := fun {e} hgt_e ↦ by
    by_contra hlt; have hge : p ^ (e + 1) ≤ p ^ w := Nat.pow_le_pow_right hp.pos (by omega); omega
  rcases hp_mem with rfl | rfl | rfl | rfl
  · have hq6 : 6 ≤ B.qQ := by obtain ⟨c, hc⟩ := hpq; omega
    have hw_le4 : w ≤ 4 := hpow_le (by decide)
    rcases (by omega : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) with hw | hw | hw | hw
    · rw [hw] at hok_r hv_spec
      obtain ⟨ks, hnodup, hmem_ks, _, hskip⟩ := hB.keep_of_checkAllParts ht_ord hp
        (show 5 < B.qQ by omega) hok_r hv_spec rfl hc_ver.2.2.2.2.1
      rw [skipSixTen, beq_iff_eq] at hskip
      rcases (show B.qQ = 6 ∨ 8 ≤ B.qQ by obtain ⟨c, hc⟩ := hpq; omega) with hq_eq6 | hq8
      · rcases List.mem_map.mp (hskip ▸ (by decide : 6 ∈ [6, 10])) with ⟨k6, _, hr6⟩
        have h3r6 : 3 ∣ (B.basket k6).r := by rw [hr6]; decide
        obtain ⟨_, hcop3_l⟩ := hB.localLift_M0_mod_prime (p := 3) (by decide)
          (by rw [hq_eq6]; decide) h3r6
        have h3d : 3 ∣ d := hcop3_l.dvd_of_dvd_mul_right
          (dvd_trans h3r6 (hB.r_dvd_addOrderOf_M0_mul_localLift k6))
        exact absurd (hp_six ⟨hq_eq6, h3d⟩) (by decide)
      · exact hB.eliminate_reach ht_ord hv_spec hnodup hmem_ks hskip
          [(2, 1, 1), (5, 1, 2), (7, 1, 4)] (fun q hq ↦ by
            have hb : q.1 ≤ 7 ∧ 1 ≤ q.2.1 ∧ q.2.1 < 2 := by revert q hq; decide
            exact ⟨by omega, hb.2⟩) hc_ver.2.2.2.2.2.2.2.2
    · exact hfalse_of hw (by omega) rfl hc_ver.2.2.2.2.2.1
    · exact hfalse_of hw (by omega) rfl hc_ver.2.2.2.2.2.2.1
    · exact hfalse_of hw (by omega) rfl hc_ver.2.2.2.2.2.2.2.1
  · have hq6 : 6 ≤ B.qQ := by obtain ⟨c, hc⟩ := hpq; omega
    have hw_le2 : w ≤ 2 := hpow_le (by decide)
    rcases (by omega : w = 1 ∨ w = 2) with hw | hw
    exacts [hfalse_of hw (by omega) rfl hc_ver.2.2.1, hfalse_of hw (by omega) rfl hc_ver.2.2.2.1]
  · have hw_le1 : w ≤ 1 := hpow_le (by decide)
    exact hfalse_of (by omega) (by omega) rfl hc_ver.2.1
  · have hw_le1 : w ≤ 1 := hpow_le (by decide)
    exact hfalse_of (by omega) (by omega) rfl hc_ver.1

/-- Whenever $q_{\mathbb{Q}}(B) \ge 5$ on a Kawamata--Viehweg basket,
$q_{\mathrm{W}}(B) = q_{\mathbb{Q}}(B)$. -/
theorem fanoWeilIndex_eq_qQ_of_five_le (hq : 5 ≤ B.qQ) : B.fanoWeilIndex = B.qQ := by
  by_contra hne; exact absurd (hB.qQ_le_four_of_fanoWeilIndex_ne hne) (by omega)

/-- Whenever $q_{\mathbb{Q}}(B) \ge 5$ on a Kawamata--Viehweg basket,
$\gcd(q_{\mathbb{Q}}(B), r(B)) = 1$. -/
theorem coprime_qQ_gorensteinIndex_of_five_le (hq : 5 ≤ B.qQ) :
    Nat.Coprime B.qQ B.gorensteinIndex :=
  hB.fanoWeilIndex_eq_qQ_iff_coprime_gorensteinIndex.mp (hB.fanoWeilIndex_eq_qQ_of_five_le hq)

/-- Whenever $q_{\mathbb{Q}}(B) \ge 5$ on a Kawamata--Viehweg basket,
$\gcd(q_{\mathbb{Q}}(B), |T|) = 1$. -/
theorem coprime_qQ_card_of_five_le (hq : 5 ≤ B.qQ) : Nat.Coprime B.qQ (Nat.card T) :=
  hB.coprime_qQ_card_of_fanoWeilIndex_eq_qQ (hB.fanoWeilIndex_eq_qQ_of_five_le hq)
end SharedReachabilityBridge
end OrbifoldFanoBasket.IsKawamataViehweg

section PolarizedThreefoldConsequences
local notation "WeilCl[" K ", " X "]" =>
  TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ClassGroup
    (@TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X inferInstance
      (Scheme.IsThreefoldOver.isNoetherian K))
namespace WeilFanoPolarization.IsPolarized
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsProjectiveThreefoldOver K] {T : Type v} [AddCommGroup T]
  {P : WeilFanoPolarization K X T} (hP : P.IsPolarized)
include hP
/-- Polarized prime torsion bound: on any projective threefold $X$ over $K$ polarized by
$(B, [A_X], [K_X], \iota)$, every $c \in \mathrm{im}(\iota)$ of prime additive order $p$ satisfies
$p \in \{2, 3, 5, 7\}$. -/
theorem addOrderOf_mem_of_mem_range_of_prime {c : WeilCl[K, X]} (hc : c ∈ P.torsionHom.range)
    (hp : (addOrderOf c).Prime) : addOrderOf c ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  obtain ⟨t, rfl⟩ := hc
  rw [addOrderOf_injective P.torsionHom hP.torsionHom_injective] at hp ⊢
  exact hP.isKawamataViehweg.addOrderOf_mem_of_prime hp

/-- Whenever $q_{\mathbb{Q}}(B) \ge 5$ on a polarized projective threefold $X$ over $K$, $-[K_X]$ is
$q_{\mathbb{Q}}(B)$-divisible in $\mathrm{Cl}(X)$. -/
theorem exists_qQ_zsmul_eq_neg_canonical_of_five_le (hq : 5 ≤ P.basket.qQ) :
    ∃ D : WeilCl[K, X], (P.basket.qQ : ℤ) • D = -P.canonicalClass := by
  rw [← hP.isKawamataViehweg.fanoWeilIndex_eq_qQ_of_five_le hq]
  exact hP.exists_fanoWeilIndex_zsmul_eq_neg_canonical

/-- Contrapositively, when $[A_X]$ is $\mathbb{Z}$-torsion-free modulo $\mathrm{im}(\iota)$,
non-divisibility of $-[K_X]$ by $q_{\mathbb{Q}}(B)$ in $\mathbb{Z}[A_X] + \mathrm{im}(\iota)$
implies $q_{\mathbb{Q}}(B) \le 4$. -/
theorem qQ_le_four_of_not_exists_qQ_zsmul_eq_neg_canonicalClass
    (htf : ∀ (m : ℤ) (t : T), m • P.ampleClass + P.torsionHom t = 0 → m = 0)
    (hndiv : ¬ ∃ (m : ℤ) (t : T),
      (P.basket.qQ : ℤ) • (m • P.ampleClass + P.torsionHom t) = -P.canonicalClass) :
    P.basket.qQ ≤ 4 :=
  hP.isKawamataViehweg.qQ_le_four_of_fanoWeilIndex_ne fun heq ↦
    hndiv ((hP.exists_qQ_zsmul_eq_neg_canonicalClass_iff htf).mpr heq)
end WeilFanoPolarization.IsPolarized
end PolarizedThreefoldConsequences
end PrimeTorsionAndProkhorovBound
end AlgebraicGeometry
end
