/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Khovanov.LadybugCerts
public import TauCeti.KnotTheory.PDCode.VertexResolution
public import TauCeti.KnotTheory.Khovanov.Resolution.Cube

/-!
# Bridge Between `TauCeti.PDCode` and Computable Ladybug Certificates

Connects normalized `TauCeti.PDCode` diagrams on `n ∈ {2, 3}` crossings (`D.halfEdge = 1`,
`D.overPair = fun _ ↦ true`) to the computable `Nat`-level predicates and kernel-verified
certificates in `PaperLib.KnotTheory.Khovanov.LadybugCerts`.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. **27** (2014),
  983–1042, Lemmas 5.5 and 5.7, doi:10.1090/S0894-0347-2014-00785-2.
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category, and products*,
  Geom. Topol. **24** (2020), 623–745, Proposition 6.1, doi:10.2140/gt.2020.24.623.
-/

public section

namespace PaperLib.KhovanovHomotopy

open TauCeti TauCeti.PDCode

/-! ### 1. Canonical Arc-Pair Lists and `pairLookupNat` -/

/-- Canonical sorted list of unordered arc pairs `(a, b)` (`a < b`) of `D.edgePair`. -/
@[expose] def edgePairsNat {n : ℕ} (D : PDCode n) : List (ℕ × ℕ) :=
  canonPairs (4 * n) (fun x ↦ if h : x < 4 * n then (D.edgePair.val ⟨x, h⟩).val else x)

lemma edgePairsNat_def {n : ℕ} (D : PDCode n) :
    edgePairsNat D =
      canonPairs (4 * n) (fun x ↦ if h : x < 4 * n then (D.edgePair.val ⟨x, h⟩).val else x) :=
  rfl

/-- Cube vertex bitmask in `{0, ..., 7}` encoding `S : Finset (Fin 3)`. -/
@[expose] def vertexMask3 (S : Finset (Fin 3)) : ℕ :=
  (if (0 : Fin 3) ∈ S then 1 else 0) +
  (if (1 : Fin 3) ∈ S then 2 else 0) +
  (if (2 : Fin 3) ∈ S then 4 else 0)

lemma vertexMask3_lt (S : Finset (Fin 3)) : vertexMask3 S < 8 := by
  unfold vertexMask3; split_ifs <;> omega

lemma vertexMask3_testBit (S : Finset (Fin 3)) (c : Fin 3) :
    (vertexMask3 S).testBit c.val = decide (c ∈ S) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl <;>
    by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    (simp only [vertexMask3, h0, h1, h2, decide_true, decide_false, ↓reduceIte]; decide)

lemma canonPairsAux_congr {f g : ℕ → ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, f x = g x) :
    canonPairsAux f xs = canonPairsAux g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [canonPairsAux_cons, h a (by simp)]
    rw [ih (fun x hx ↦ h x (by simp [hx]))]

lemma canonPairs_congr {m : ℕ} {f g : ℕ → ℕ} (h : ∀ x < m, f x = g x) :
    canonPairs m f = canonPairs m g :=
  canonPairsAux_congr fun x hx ↦ h x (List.mem_range.1 hx)

lemma pairLookupNat_eq_of_mem {f : ℕ → ℕ} (hinv : ∀ x, f (f x) = x)
    {L : List (ℕ × ℕ)} (hL : ∀ p ∈ L, f p.1 = p.2)
    {x : ℕ} (hx : ∃ p ∈ L, p.1 = x ∨ p.2 = x) :
    pairLookupNat L x = f x := by
  induction L with
  | nil => obtain ⟨_, hp, _⟩ := hx; cases hp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [pairLookupNat_cons]
    by_cases hxa : x = a
    · subst hxa; simp [hL (x, b) (by simp)]
    · have hxaB : (x == a) = false := beq_false_of_ne hxa
      simp only [hxaB, Bool.false_eq_true, ↓reduceIte]
      by_cases hxb : x = b
      · subst hxb
        have hfa : f a = x := hL (a, x) (by simp)
        simp [← hfa, hinv]
      · have hxbB : (x == b) = false := beq_false_of_ne hxb
        simp only [hxbB, Bool.false_eq_true, ↓reduceIte]
        refine ih (fun q hq ↦ hL q (by simp [hq])) ?_
        obtain ⟨q, hq, hq'⟩ := hx
        rcases List.mem_cons.1 hq with rfl | hqr
        · rcases hq' with h | h
          · exact absurd h.symm hxa
          · exact absurd h.symm hxb
        · exact ⟨q, hqr, hq'⟩

/-- `pairLookupNat` on `canonPairs m f` recovers `f x` for any fixed-point-free involution `f` on
`0 .. m - 1`. -/
lemma pairLookupNat_canonPairs {m : ℕ} {f : ℕ → ℕ}
    (hlt : ∀ x < m, f x < m) (hinv : ∀ x < m, f (f x) = x) (hne : ∀ x < m, f x ≠ x)
    {x : ℕ} (hx : x < m) :
    pairLookupNat (canonPairs m f) x = f x := by
  let g : ℕ → ℕ := fun y ↦ if y < m then f y else y
  have hginv : ∀ y, g (g y) = y := fun y ↦ by
    by_cases hy : y < m
    · simp [g, hy, hlt y hy, hinv y hy]
    · simp [g, hy]
  have hcongr : canonPairs m f = canonPairs m g :=
    canonPairs_congr fun y hy ↦ by simp [g, hy]
  rw [hcongr]
  have haux_mem :
      ∀ (xs : List ℕ) (p : ℕ × ℕ), p ∈ canonPairsAux g xs → g p.1 = p.2 := by
    intro xs p hp
    induction xs with
    | nil => cases hp
    | cons a rest ih =>
      simp only [canonPairsAux_cons] at hp
      split_ifs at hp with hlt'
      · rcases List.mem_cons.1 hp with rfl | hpr
        · rfl
        · exact ih hpr
      · exact ih hp
  have haux_cov : ∀ (xs : List ℕ) (y : ℕ), y ∈ xs → g y ∈ xs → g y ≠ y →
      ∃ p ∈ canonPairsAux g xs, p.1 = y ∨ p.2 = y := by
    intro xs y hy hgy hne'
    have hlt_or : y < g y ∨ g y < y := by omega
    rcases hlt_or with hlt' | hgt'
    · refine ⟨(y, g y), ?_, Or.inl rfl⟩
      clear hgy hne'
      induction xs with
      | nil => cases hy
      | cons a rest ih =>
        simp only [canonPairsAux_cons]
        rcases List.mem_cons.1 hy with rfl | hyr
        · simp [hlt']
        · split_ifs
          · exact List.mem_cons_of_mem _ (ih hyr)
          · exact ih hyr
    · refine ⟨(g y, y), ?_, Or.inr rfl⟩
      have hgy_lt : g y < g (g y) := by rwa [hginv]
      clear hy hne' hgt'
      induction xs with
      | nil => cases hgy
      | cons a rest ih =>
        simp only [canonPairsAux_cons]
        rcases List.mem_cons.1 hgy with heq | hgyr
        · subst heq
          simp only [hgy_lt, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
          exact Or.inl (hginv _).symm
        · split_ifs
          · exact List.mem_cons_of_mem _ (ih hgyr)
          · exact ih hgyr
  have hres := pairLookupNat_eq_of_mem hginv (haux_mem (List.range m))
    (haux_cov (List.range m) x (List.mem_range.2 hx)
      (List.mem_range.2 (by simp [g, hx, hlt x hx])) (by simp [g, hx, hne x hx]))
  rw [canonPairs_def]
  simpa [g, hx] using hres

/-- `pairLookupNat (edgePairsNat D)` agrees with `D.edgePair.val` on every half-edge. -/
lemma pairLookupNat_edgePairsNat {n : ℕ} (D : PDCode n) (x : Fin (4 * n)) :
    pairLookupNat (edgePairsNat D) x.val = (D.edgePair.val x).val := by
  have h := pairLookupNat_canonPairs (m := 4 * n)
    (f := fun y ↦ if h : y < 4 * n then (D.edgePair.val ⟨y, h⟩).val else y)
    (fun y hy ↦ by simp [hy])
    (fun y hy ↦ by simp only [hy, ↓reduceDIte, Fin.is_lt, D.edgePair.apply_apply])
    (fun y hy ↦ by
      simp only [hy, ↓reduceDIte]
      intro heq; exact D.edgePair.apply_ne ⟨y, hy⟩ (Fin.ext heq))
    x.isLt
  simpa [edgePairsNat, x.isLt] using h

/-! ### 2. Exact Correspondence Between `orbitCount` and `orbitCountNat` -/

private lemma isOrbitMinAux_spec {m : ℕ} (p : Equiv.Perm (Fin m)) (f : ℕ → ℕ)
    (hf : ∀ x : Fin m, f x.val = (p x).val) (x : Fin m) :
    ∀ fuel (k : ℕ),
      isOrbitMinAux f x.val fuel ((p ^ (k + 1)) x).val = true ↔
        ∀ j < fuel, (∀ i < j, (p ^ (k + 1 + i)) x ≠ x) →
          (p ^ (k + 1 + j)) x ≠ x → x.val ≤ ((p ^ (k + 1 + j)) x).val := by
  intro fuel
  induction fuel with
  | zero => intro k; simp [isOrbitMinAux_zero]
  | succ fuel ih =>
    intro k
    rw [isOrbitMinAux_succ]
    by_cases h1 : ((p ^ (k + 1)) x).val == x.val
    · have heq : (p ^ (k + 1)) x = x := Fin.ext (by simpa using h1)
      simp only [h1, ↓reduceIte, true_iff]
      intro j _ hprev hne
      cases j with
      | zero => exact absurd heq (by simpa using hne)
      | succ j' => exact absurd heq (by simpa using hprev 0 (Nat.zero_lt_succ _))
    · have hne0 : (p ^ (k + 1)) x ≠ x := fun heq ↦ h1 (by simp [heq])
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : ((p ^ (k + 1)) x).val < x.val
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        have h0 := hall 0 (Nat.zero_lt_succ _) (fun _ hi ↦ by omega) (by simpa using hne0)
        simp only [Nat.add_zero] at h0
        omega
      · simp only [hlt, ↓reduceIte]
        have hstep : f ((p ^ (k + 1)) x).val = ((p ^ (k + 2)) x).val := by
          rw [hf, ← Equiv.Perm.mul_apply, ← pow_succ']
        rw [hstep, ih (k + 1)]
        constructor
        · intro h j hj hprev hne
          cases j with
          | zero => simp only [Nat.add_zero]; omega
          | succ j' =>
            have hk : k + 1 + (j' + 1) = k + 1 + 1 + j' := by omega
            rw [hk] at hne ⊢
            exact h j' (Nat.lt_of_succ_lt_succ hj) (fun i hi ↦ by
              have := hprev (i + 1) (Nat.succ_lt_succ hi)
              rwa [show k + 1 + (i + 1) = k + 1 + 1 + i by omega] at this) hne
        · intro h j hj hprev hne
          have h' := h (j + 1) (Nat.succ_lt_succ hj) (fun i hi ↦ by
            cases i with
            | zero => simpa using hne0
            | succ i' =>
              have := hprev i' (Nat.lt_of_succ_lt_succ hi)
              rwa [show k + 1 + 1 + i' = k + 1 + (i' + 1) by omega] at this)
            (by rwa [show k + 1 + (j + 1) = k + 1 + 1 + j by omega])
          rwa [show k + 1 + (j + 1) = k + 1 + 1 + j by omega] at h'

private lemma isOrbitMinAux_iff_minimal {m : ℕ} (p : Equiv.Perm (Fin m)) (f : ℕ → ℕ)
    (hf : ∀ x : Fin m, f x.val = (p x).val) (x : Fin m) :
    isOrbitMinAux f x.val m (f x.val) = true ↔
      ∀ y : Fin m, p.SameCycle x y → x.val ≤ y.val := by
  have h1 : f x.val = ((p ^ (0 + 1)) x).val := by simp [hf]
  rw [h1, isOrbitMinAux_spec p f hf x m 0]
  constructor
  · intro h y hcy
    have hex : ∃ t : ℕ, (p ^ t) x = y := by
      obtain ⟨k, rfl⟩ := hcy
      have hdpos : 0 < orderOf p := orderOf_pos p
      have hd : p ^ orderOf p = 1 := pow_orderOf_eq_one p
      let d : ℕ := orderOf p
      let r : ℕ := Int.toNat (k % (d : ℤ))
      refine ⟨r, ?_⟩
      have hmod : (r : ℤ) = k % (d : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Int.ofNat_ne_zero.2 hdpos.ne'))
      have hk : k = (d : ℤ) * (k / (d : ℤ)) + (r : ℤ) := by
        rw [hmod, Int.mul_ediv_add_emod]
      rw [hk, zpow_add, zpow_mul, zpow_natCast, hd, one_zpow, one_mul, zpow_natCast]
    classical
    let t := Nat.find hex
    have ht : (p ^ t) x = y := Nat.find_spec hex
    by_cases ht0 : t = 0
    · rw [ht0, pow_zero] at ht; subst ht; exact le_rfl
    · have hprev : ∀ i < t - 1, (p ^ (0 + 1 + i)) x ≠ x := by
        intro i hi heq
        have hlt : t - (i + 1) < t := by omega
        have hpow : (p ^ (t - (i + 1))) x = y := by
          have hsplit : t = (t - (i + 1)) + (i + 1) := by omega
          rw [hsplit, pow_add, Equiv.Perm.mul_apply] at ht
          have heq' : (p ^ (i + 1)) x = x := by simpa [Nat.add_comm] using heq
          rwa [heq'] at ht
        exact Nat.find_min hex hlt hpow
      have ht_le : t - 1 < m := by
        by_contra hge
        push Not at hge
        have hinj : Function.Injective (fun i : Fin (m + 1) ↦ (p ^ i.val) x) := by
          intro i j hij
          by_contra hne
          wlog hlt_ij : i.val < j.val generalizing i j
          · exact this hij.symm (Ne.symm hne) (by omega)
          have hloop : (p ^ (j.val - i.val)) x = x := by
            have hjs : j.val = i.val + (j.val - i.val) := by omega
            have hij' : (p ^ i.val) ((p ^ (j.val - i.val)) x) = (p ^ i.val) x := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, ← hjs]; exact hij.symm
            exact (p ^ i.val).injective hij'
          have hshort : (p ^ (t - (j.val - i.val))) x = y := by
            have hts : t = (t - (j.val - i.val)) + (j.val - i.val) := by omega
            rw [hts, pow_add, Equiv.Perm.mul_apply, hloop] at ht
            exact ht
          exact Nat.find_min hex (by omega) hshort
        have hcard := Fintype.card_le_of_injective _ hinj
        simp at hcard
      by_cases hxy : y = x
      · subst hxy; exact le_rfl
      · have hres := h (t - 1) ht_le hprev (by
          rw [show 0 + 1 + (t - 1) = t by omega, ht]; exact hxy)
        rwa [show 0 + 1 + (t - 1) = t by omega, ht] at hres
  · intro h j _ _ _
    exact h ((p ^ (0 + 1 + j)) x) ⟨(0 + 1 + j : ℕ), by rw [zpow_natCast]⟩

/-- `TauCeti.orbitCount p` equals the computable `orbitCountNat m f`. -/
lemma orbitCount_eq_orbitCountNat {m : ℕ} (p : Equiv.Perm (Fin m)) (f : ℕ → ℕ)
    (hf : ∀ x : Fin m, f x.val = (p x).val) :
    orbitCount p = orbitCountNat m f := by
  classical
  rw [orbitCount_def, orbitCountNat_def]
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun x : Fin m ↦ isOrbitMinAux f x.val m (f x.val))
  have hcount : (List.range m).countP (fun x ↦ isOrbitMinAux f x m (f x)) = S.card := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.range m).filter (fun x ↦ isOrbitMinAux f x m (f x))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun (x : ℕ) hx ↦ ⟨x, by
        have := List.mem_toFinset.1 hx
        exact List.mem_range.1 (List.mem_filter.1 this).1⟩) ?_ ?_ ?_
    · intro x hx
      have hmem := List.mem_filter.1 (List.mem_toFinset.1 hx)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem.2⟩
    · intro _ _ _ _ h
      exact congrArg Fin.val h
    · intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      exact ⟨y.val,
        List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 y.isLt, hy'⟩), rfl⟩
  rw [hcount, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let φ : S → Quotient (Equiv.Perm.SameCycle.setoid p) := fun x ↦ ⟦x.1⟧
  refine (Fintype.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)).symm
  · intro x y hxy
    have hcy : p.SameCycle x.1 y.1 := Quotient.exact hxy
    have hx := (isOrbitMinAux_iff_minimal p f hf x.1).1 (Finset.mem_filter.1 x.2).2 y.1 hcy
    have hy := (isOrbitMinAux_iff_minimal p f hf y.1).1 (Finset.mem_filter.1 y.2).2 x.1 hcy.symm
    exact Subtype.ext (Fin.ext (le_antisymm hx hy))
  · intro q
    induction q using Quotient.ind with
    | _ z =>
      let orb : Finset (Fin m) := Finset.univ.filter (fun y : Fin m ↦ p.SameCycle z y)
      have hne : orb.Nonempty :=
        ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩
      let x := orb.min' hne
      have hx_mem : x ∈ orb := Finset.min'_mem orb hne
      have hzx : p.SameCycle z x := (Finset.mem_filter.1 hx_mem).2
      have hxmin : x ∈ S := by
        refine Finset.mem_filter.2
          ⟨Finset.mem_univ _, (isOrbitMinAux_iff_minimal p f hf x).2 ?_⟩
        intro y hxy
        exact Finset.min'_le orb y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hzx.trans hxy⟩)
      exact ⟨⟨x, hxmin⟩, Quotient.sound hzx.symm⟩

/-! ### 3. Permutation Value Formulas for Normalized Diagrams -/

private lemma crossingSlotEquiv_div_mod {n : ℕ} (x : Fin (4 * n)) :
    crossingSlotEquiv n (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩) = x := by
  ext
  rw [crossingSlotEquiv_apply_val]
  dsimp only
  omega

/-- For a normalized diagram (`D.halfEdge = 1`), `D.facePerm` agrees with `facePermNat`. -/
lemma facePerm_val_eq {n : ℕ} (D : PDCode n) (hh : D.halfEdge = 1) (x : Fin (4 * n)) :
    (D.facePerm x).val = facePermNat (edgePairsNat D) x.val := by
  have hx : D.halfEdge
      (crossingSlotEquiv n (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)) = x := by
    rw [hh]; exact crossingSlotEquiv_div_mod x
  have hrot : (D.crossingRotation x).val = rotSlotNat x.val := by
    conv_lhs => rw [← hx]
    rw [D.crossingRotation_crossing, crossing_apply, hh, Equiv.Perm.one_apply,
      crossingSlotEquiv_apply_val]
    have hmod : ((⟨x.val % 4, by omega⟩ : Fin 4) + 1).val = (x.val % 4 + 1) % 4 := rfl
    rw [hmod, rotSlotNat_def]
    dsimp only
    omega
  rw [facePerm_apply, facePermNat_def, ← hrot, pairLookupNat_edgePairsNat]

private lemma slotSmoothing_val (b : Bool) (s : Fin 4) :
    (slotSmoothing b s).val = slotSmoothNat b s.val := by
  cases b <;> fin_cases s <;>
    (simp only [slotSmoothing_true, slotSmoothing_false, slotSmoothNat_def]; decide)

/-- For a normalized diagram (`D.halfEdge = 1`), `D.smoothingTurn` agrees with `slotSmoothNat`. -/
lemma smoothingTurn_val_eq {n : ℕ} (D : PDCode n) (hh : D.halfEdge = 1)
    (b : Fin n → Bool) (x : Fin (4 * n)) :
    (D.smoothingTurn b x).val =
      (x.val / 4) * 4 + slotSmoothNat (b ⟨x.val / 4, by omega⟩) (x.val % 4) := by
  have hx : D.halfEdge
      (crossingSlotEquiv n (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)) = x := by
    rw [hh]; exact crossingSlotEquiv_div_mod x
  conv_lhs => rw [← hx]
  rw [D.smoothingTurn_crossing, crossing_apply, hh, Equiv.Perm.one_apply,
    crossingSlotEquiv_apply_val, slotSmoothing_val]
  dsimp only
  omega

/-- For a normalized `PDCode 2`, `D.statePerm s` agrees with `statePerm2Nat`. -/
lemma statePerm2_val_eq (D : PDCode 2) (hh : D.halfEdge = 1) (ho : ∀ i, D.overPair i = true)
    (s : Fin 2 → Bool) (x : Fin 8) :
    (D.statePerm s x).val = statePerm2Nat (edgePairsNat D) (s 0) (s 1) x.val := by
  rw [statePerm_apply, smoothingTurn_val_eq D hh, statePerm2Nat_def, smoothTurn2Nat_def,
    pairLookupNat_edgePairsNat]
  have hsc : ∀ i : Fin 2, D.smoothingChoice s i = s i := fun i ↦ by
    cases hsi : s i
    · rw [D.smoothingChoice_of_false hsi, ho i]; rfl
    · rw [D.smoothingChoice_of_true hsi, ho i]
  rw [hsc]
  have hy : (D.edgePair.val x).val < 8 := (D.edgePair.val x).isLt
  have hdiv : (D.edgePair.val x).val / 4 = 0 ∨ (D.edgePair.val x).val / 4 = 1 := by omega
  rcases hdiv with h0 | h1
  · have hfin : (⟨(D.edgePair.val x).val / 4, by omega⟩ : Fin 2) = 0 := Fin.ext h0
    rw [hfin, h0]; rfl
  · have hfin : (⟨(D.edgePair.val x).val / 4, by omega⟩ : Fin 2) = 1 := Fin.ext h1
    rw [hfin, h1]; rfl

/-- For a normalized `PDCode 3`, `D.statePerm (cubeState S)` agrees with `statePerm3Nat`. -/
lemma statePerm3_val_eq (D : PDCode 3) (hh : D.halfEdge = 1) (ho : ∀ i, D.overPair i = true)
    (S : Finset (Fin 3)) (x : Fin 12) :
    (D.statePerm (cubeState S) x).val =
      statePerm3Nat (edgePairsNat D) (vertexMask3 S) x.val := by
  rw [statePerm_apply, smoothingTurn_val_eq D hh, statePerm3Nat_def, smoothTurn3Nat_def,
    pairLookupNat_edgePairsNat]
  have hsc : ∀ i : Fin 3, D.smoothingChoice (cubeState S) i = !(vertexMask3 S).testBit i.val := by
    intro i
    rw [vertexMask3_testBit]
    by_cases hi : i ∈ S
    · have hcs : cubeState S i = false := by simp [cubeState_apply, hi]
      rw [D.smoothingChoice_of_false hcs, ho i]; simp [hi]
    · have hcs : cubeState S i = true := by simp [cubeState_apply, hi]
      rw [D.smoothingChoice_of_true hcs, ho i]; simp [hi]
  rw [hsc]

/-! ### 4. Planarity Bridge (`isPlanar2Nat` and `isPlanar3Nat`) -/

private lemma same_monodromy_orbit_crossing {n : ℕ} (D : PDCode n) (hh : D.halfEdge = 1)
    (i : Fin n) (k l : Fin 4) :
    crossingSlotEquiv n (i, l) ∈
      MulAction.orbit D.toPermutationTriple.monodromyGroup (crossingSlotEquiv n (i, k)) := by
  have hpow : ∀ d : ℕ, (D.crossingRotation ^ d) (crossingSlotEquiv n (i, k)) =
      crossingSlotEquiv n (i, ⟨(k.val + d) % 4, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero]
      exact congrArg (crossingSlotEquiv n)
        (Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt k.isLt).symm))
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have h1 := D.crossingRotation_crossing i ⟨(k.val + d) % 4, by omega⟩
      rw [hh, Equiv.Perm.one_apply, crossing_apply, hh, Equiv.Perm.one_apply] at h1
      rw [h1]
      refine congrArg (crossingSlotEquiv n) (Prod.ext rfl (Fin.ext ?_))
      change ((k.val + d) % 4 + 1) % 4 = (k.val + (d + 1)) % 4
      omega
  refine ⟨⟨D.crossingRotation ^ ((4 + l.val - k.val) % 4),
    pow_mem D.crossingRotation_mem_monodromyGroup _⟩, ?_⟩
  change (D.crossingRotation ^ ((4 + l.val - k.val) % 4)) (crossingSlotEquiv n (i, k)) = _
  rw [hpow]
  exact congrArg (crossingSlotEquiv n) (Prod.ext rfl (Fin.ext (by dsimp only; omega)))

private lemma same_monodromy_orbit_of_adj {n : ℕ} (D : PDCode n) (hh : D.halfEdge = 1)
    {i j : Fin n}
    (hadj : ∃ k : Fin 4, (D.edgePair.val (crossingSlotEquiv n (i, k))).val / 4 = j.val) :
    crossingSlotEquiv n (j, 0) ∈
      MulAction.orbit D.toPermutationTriple.monodromyGroup (crossingSlotEquiv n (i, 0)) := by
  obtain ⟨k, hk⟩ := hadj
  have h1 := same_monodromy_orbit_crossing D hh i 0 k
  set y := D.edgePair.val (crossingSlotEquiv n (i, k))
  have h2 :
      y ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup (crossingSlotEquiv n (i, k)) :=
    ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩
  have hy : y = crossingSlotEquiv n (j, ⟨y.val % 4, by omega⟩) := by
    have := crossingSlotEquiv_div_mod y
    have hj : (⟨y.val / 4, by omega⟩ : Fin n) = j := Fin.ext hk
    rw [hj] at this; exact this.symm
  have h3 := same_monodromy_orbit_crossing D hh j ⟨y.val % 4, by omega⟩ 0
  rw [← hy] at h3
  have e1 := MulAction.orbit_eq_iff.2 h1
  have e2 := MulAction.orbit_eq_iff.2 h2
  have e3 := MulAction.orbit_eq_iff.2 h3
  exact MulAction.orbit_eq_iff.1 (e3.trans (e2.trans e1))

private lemma crossingRotation_div_four {n : ℕ} (D : PDCode n) (hh : D.halfEdge = 1)
    (x : Fin (4 * n)) : (D.crossingRotation x).val / 4 = x.val / 4 := by
  have hx : D.halfEdge
      (crossingSlotEquiv n (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)) = x := by
    rw [hh]; exact crossingSlotEquiv_div_mod x
  conv_lhs => rw [← hx]
  rw [D.crossingRotation_crossing, crossing_apply, hh, Equiv.Perm.one_apply,
    crossingSlotEquiv_apply_val]
  dsimp only
  omega

/-- Planarity of a normalized `PDCode 2` implies `isPlanar2Nat (edgePairsNat D) = true`. -/
lemma isPlanar2Nat_of_isPlanar (D : PDCode 2) (hh : D.halfEdge = 1) (hD : D.IsPlanar) :
    isPlanar2Nat (edgePairsNat D) = true := by
  have hf := (isPlanar_iff_faceCount_eq D).1 hD
  rw [faceCount_def,
    orbitCount_eq_orbitCountNat D.facePerm (facePermNat (edgePairsNat D))
      (fun x ↦ (facePerm_val_eq D hh x).symm)] at hf
  rw [isPlanar2Nat_def, beq_iff_eq, hf]
  congr 1; congr 1
  rw [compCount2Nat_def]
  have hcr : ∀ x : Fin 8, ∃ o : Fin 2,
      x ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup (crossingSlotEquiv 2 (o, 0)) := by
    intro x
    refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
    have h :=
      same_monodromy_orbit_crossing D hh ⟨x.val / 4, by omega⟩ 0 ⟨x.val % 4, by omega⟩
    rwa [crossingSlotEquiv_div_mod] at h
  by_cases hadj : (List.range 4).any (fun k ↦ pairLookupNat (edgePairsNat D) k ≥ 4) = true
  · simp only [hadj, ↓reduceIte]
    rw [List.any_eq_true] at hadj
    obtain ⟨k, hk, hge⟩ := hadj
    have hk4 : k < 4 := List.mem_range.1 hk
    have h01 : crossingSlotEquiv 2 (1, 0) ∈
        MulAction.orbit D.toPermutationTriple.monodromyGroup (crossingSlotEquiv 2 (0, 0)) := by
      refine same_monodromy_orbit_of_adj D hh ⟨⟨k, hk4⟩, ?_⟩
      have hval : (crossingSlotEquiv 2 (0, ⟨k, hk4⟩)).val = k := by
        rw [crossingSlotEquiv_apply_val]; dsimp only; omega
      have hlk := pairLookupNat_edgePairsNat D (crossingSlotEquiv 2 (0, ⟨k, hk4⟩))
      rw [hval] at hlk
      have hlt : (D.edgePair.val (crossingSlotEquiv 2 (0, ⟨k, hk4⟩))).val < 8 := Fin.isLt _
      have hge' : pairLookupNat (edgePairsNat D) k ≥ 4 := by simpa using hge
      omega
    have hsub : Subsingleton D.toPermutationTriple.MonodromyOrbit := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      induction q₁ using Quotient.ind with
      | _ x₁ =>
        induction q₂ using Quotient.ind with
        | _ x₂ =>
          have hall (x : Fin 8) : x ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup
              (crossingSlotEquiv 2 (0, 0)) := by
            obtain ⟨o, ho⟩ := hcr x
            fin_cases o
            · exact ho
            · exact MulAction.orbit_eq_iff.1
                ((MulAction.orbit_eq_iff.2 ho).trans (MulAction.orbit_eq_iff.2 h01))
          have e1 := MulAction.orbit_eq_iff.2 (hall x₁)
          have e2 := MulAction.orbit_eq_iff.2 (hall x₂)
          exact Quotient.sound (MulAction.orbitRel_apply.2
            (MulAction.orbit_eq_iff.1 (e1.trans e2.symm)))
    have hne : Nonempty D.toPermutationTriple.MonodromyOrbit :=
      ⟨Quotient.mk _ (crossingSlotEquiv 2 (0, 0))⟩
    exact Nat.card_unique
  · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
    have hno : ∀ x : Fin 8, (D.edgePair.val x).val / 4 = x.val / 4 := by
      intro x
      by_cases hx4 : x.val < 4
      · have hnot : ¬ (pairLookupNat (edgePairsNat D) x.val ≥ 4) := fun hge ↦
          hadj (List.any_eq_true.2 ⟨x.val, List.mem_range.2 hx4, by simpa using hge⟩)
        rw [pairLookupNat_edgePairsNat] at hnot
        omega
      · by_contra hne
        have hlt : (D.edgePair.val x).val < 4 := by omega
        have hnot : ¬ (pairLookupNat (edgePairsNat D) (D.edgePair.val x).val ≥ 4) := fun hge ↦
          hadj (List.any_eq_true.2
            ⟨(D.edgePair.val x).val, List.mem_range.2 hlt, by simpa using hge⟩)
        rw [pairLookupNat_edgePairsNat, D.edgePair.apply_apply] at hnot
        omega
    let f : Fin 8 → Fin 2 := fun x ↦ ⟨x.val / 4, by omega⟩
    have hinv : ∀ g ∈ D.toPermutationTriple.monodromyGroup, ∀ x : Fin 8, f (g x) = f x :=
      fun g hg x ↦ D.toPermutationTriple.apply_eq_of_mem_monodromyGroup (f := f)
        (fun y ↦ by
          rw [toPermutationTriple_σ0]; exact Fin.ext (crossingRotation_div_four D hh y))
        (fun y ↦ by rw [toPermutationTriple_σ1]; exact Fin.ext (hno y)) hg x
    let φ : D.toPermutationTriple.MonodromyOrbit → Fin 2 :=
      Quotient.lift f (fun x y hxy ↦ by
        obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.orbitRel_apply.1 hxy
        exact hinv g hg y)
    have hbij : Function.Bijective φ := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun o ↦ ⟨Quotient.mk _ (crossingSlotEquiv 2 (o, 0)), by
        change (⟨(crossingSlotEquiv 2 (o, 0)).val / 4, _⟩ : Fin 2) = o
        apply Fin.ext; dsimp only; rw [crossingSlotEquiv_apply_val]; omega⟩⟩
      induction q₁ using Quotient.ind with
      | _ x₁ =>
        induction q₂ using Quotient.ind with
        | _ x₂ =>
          have hdiv : x₁.val / 4 = x₂.val / 4 := congrArg Fin.val hq
          have h1 := same_monodromy_orbit_crossing D hh ⟨x₁.val / 4, by omega⟩ 0
            ⟨x₁.val % 4, by omega⟩
          have h2 := same_monodromy_orbit_crossing D hh ⟨x₂.val / 4, by omega⟩ 0
            ⟨x₂.val % 4, by omega⟩
          rw [crossingSlotEquiv_div_mod] at h1 h2
          have heq : (⟨x₁.val / 4, by omega⟩ : Fin 2) = ⟨x₂.val / 4, by omega⟩ :=
            Fin.ext hdiv
          rw [heq] at h1
          have e1 := MulAction.orbit_eq_iff.2 h1
          have e2 := MulAction.orbit_eq_iff.2 h2
          exact Quotient.sound (MulAction.orbitRel_apply.2
            (MulAction.orbit_eq_iff.1 (e1.trans e2.symm)))
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin]

private lemma adj3Nat_iff (D : PDCode 3) (i j : Fin 3) :
    adj3Nat (edgePairsNat D) i.val j.val = true ↔
      ∃ k : Fin 4, (D.edgePair.val (crossingSlotEquiv 3 (i, k))).val / 4 = j.val := by
  rw [adj3Nat_def, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, heq⟩
    have hk4 : k < 4 := List.mem_range.1 hk
    refine ⟨⟨k, hk4⟩, ?_⟩
    have hval : (crossingSlotEquiv 3 (i, ⟨k, hk4⟩)).val = 4 * i.val + k := by
      rw [crossingSlotEquiv_apply_val]; dsimp only; omega
    have hlk := pairLookupNat_edgePairsNat D (crossingSlotEquiv 3 (i, ⟨k, hk4⟩))
    rw [hval] at hlk
    simpa [hlk] using heq
  · rintro ⟨k, hk⟩
    refine ⟨k.val, List.mem_range.2 k.isLt, ?_⟩
    have hval : (crossingSlotEquiv 3 (i, k)).val = 4 * i.val + k.val := by
      rw [crossingSlotEquiv_apply_val]; omega
    have hlk := pairLookupNat_edgePairsNat D (crossingSlotEquiv 3 (i, k))
    rw [hval] at hlk
    simp [hlk, hk]

private lemma adj3Nat_symm (D : PDCode 3) (i j : Fin 3) :
    adj3Nat (edgePairsNat D) i.val j.val = adj3Nat (edgePairsNat D) j.val i.val := by
  have himp : ∀ a b : Fin 3,
      adj3Nat (edgePairsNat D) a.val b.val = true →
        adj3Nat (edgePairsNat D) b.val a.val = true := by
    intro a b h
    obtain ⟨k, hk⟩ := (adj3Nat_iff D a b).1 h
    rw [adj3Nat_iff]
    set y := D.edgePair.val (crossingSlotEquiv 3 (a, k))
    refine ⟨⟨y.val % 4, by omega⟩, ?_⟩
    have hy : crossingSlotEquiv 3 (b, ⟨y.val % 4, by omega⟩) = y := by
      ext; rw [crossingSlotEquiv_apply_val]; dsimp only; omega
    rw [hy, D.edgePair.apply_apply, crossingSlotEquiv_apply_val]
    omega
  cases h1 : adj3Nat (edgePairsNat D) i.val j.val <;>
    cases h2 : adj3Nat (edgePairsNat D) j.val i.val
  · rfl
  · exact absurd (himp j i h2) (by simp [h1])
  · exact absurd (himp i j h1) (by simp [h2])
  · rfl

/-- Planarity of a normalized `PDCode 3` implies `isPlanar3Nat (edgePairsNat D) = true`. -/
lemma isPlanar3Nat_of_isPlanar (D : PDCode 3) (hh : D.halfEdge = 1) (hD : D.IsPlanar) :
    isPlanar3Nat (edgePairsNat D) = true := by
  have hf := (isPlanar_iff_faceCount_eq D).1 hD
  rw [faceCount_def,
    orbitCount_eq_orbitCountNat D.facePerm (facePermNat (edgePairsNat D))
      (fun x ↦ (facePerm_val_eq D hh x).symm)] at hf
  rw [isPlanar3Nat_def, beq_iff_eq, hf]
  congr 1; congr 1
  rw [compCount3Nat_def]
  have horb (x : Fin 12) :
      x ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup
        (crossingSlotEquiv 3 (⟨x.val / 4, by omega⟩, 0)) := by
    have h :=
      same_monodromy_orbit_crossing D hh ⟨x.val / 4, by omega⟩ 0 ⟨x.val % 4, by omega⟩
    rwa [crossingSlotEquiv_div_mod] at h
  have hlink (i j : Fin 3) (h : adj3Nat (edgePairsNat D) i.val j.val = true) :
      (Quotient.mk _ (crossingSlotEquiv 3 (i, 0)) : D.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (crossingSlotEquiv 3 (j, 0)) := by
    have ho := same_monodromy_orbit_of_adj D hh ((adj3Nat_iff D i j).1 h)
    exact Quotient.sound (MulAction.orbitRel_apply.2
      (MulAction.orbit_eq_iff.1 (MulAction.orbit_eq_iff.2 ho).symm))
  have hsep : ∀ {k : ℕ} (f : Fin 3 → Fin k),
      (∀ i j : Fin 3, adj3Nat (edgePairsNat D) i.val j.val = true → f i = f j) →
      (∀ x y : Fin 3, f x = f y →
        (Quotient.mk _ (crossingSlotEquiv 3 (x, 0)) : D.toPermutationTriple.MonodromyOrbit) =
          Quotient.mk _ (crossingSlotEquiv 3 (y, 0))) →
      Function.Surjective f →
      Nat.card D.toPermutationTriple.MonodromyOrbit = k := by
    intro k f hf' hback hsurj
    let F : Fin 12 → Fin k := fun x ↦ f ⟨x.val / 4, by omega⟩
    have hinv : ∀ g ∈ D.toPermutationTriple.monodromyGroup, ∀ x : Fin 12, F (g x) = F x :=
      fun g hg x ↦ D.toPermutationTriple.apply_eq_of_mem_monodromyGroup (f := F)
        (fun y ↦ by
          rw [toPermutationTriple_σ0]
          exact congrArg f (Fin.ext (crossingRotation_div_four D hh y)))
        (fun y ↦ by
          rw [toPermutationTriple_σ1]
          have ha : adj3Nat (edgePairsNat D) (y.val / 4) ((D.edgePair.val y).val / 4) = true := by
            rw [adj3Nat_iff D ⟨y.val / 4, by omega⟩ ⟨(D.edgePair.val y).val / 4, by omega⟩]
            refine ⟨⟨y.val % 4, by omega⟩, ?_⟩
            rw [crossingSlotEquiv_div_mod]
          exact (hf' ⟨y.val / 4, by omega⟩ ⟨(D.edgePair.val y).val / 4, by omega⟩ ha).symm)
        hg x
    let φ : D.toPermutationTriple.MonodromyOrbit → Fin k :=
      Quotient.lift F (fun x y hxy ↦ by
        obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.orbitRel_apply.1 hxy
        exact hinv g hg y)
    have hbij : Function.Bijective φ := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun c ↦ by
        obtain ⟨i, rfl⟩ := hsurj c
        exact ⟨Quotient.mk _ (crossingSlotEquiv 3 (i, 0)), by
          change f ⟨(crossingSlotEquiv 3 (i, 0)).val / 4, _⟩ = f i
          congr 1; apply Fin.ext; dsimp only; rw [crossingSlotEquiv_apply_val]; omega⟩⟩
      induction q₁ using Quotient.ind with
      | _ x₁ =>
        induction q₂ using Quotient.ind with
        | _ x₂ =>
          have h1 : (Quotient.mk _ x₁ : D.toPermutationTriple.MonodromyOrbit) =
              Quotient.mk _ (crossingSlotEquiv 3 (⟨x₁.val / 4, by omega⟩, 0)) :=
            Quotient.sound (MulAction.orbitRel_apply.2 (horb x₁))
          have h2 : (Quotient.mk _ x₂ : D.toPermutationTriple.MonodromyOrbit) =
              Quotient.mk _ (crossingSlotEquiv 3 (⟨x₂.val / 4, by omega⟩, 0)) :=
            Quotient.sound (MulAction.orbitRel_apply.2 (horb x₂))
          rw [h1, h2]
          exact hback ⟨x₁.val / 4, by omega⟩ ⟨x₂.val / 4, by omega⟩ hq
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hs01 := adj3Nat_symm D 0 1
  have hs02 := adj3Nat_symm D 0 2
  have hs12 := adj3Nat_symm D 1 2
  cases h01 : adj3Nat (edgePairsNat D) 0 1 <;>
    cases h02 : adj3Nat (edgePairsNat D) 0 2 <;>
    cases h12 : adj3Nat (edgePairsNat D) 1 2 <;> simp only [Bool.false_and, Bool.true_and,
      Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  · exact hsep id (fun i j hij ↦ by
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact Bool.noConfusion (hij.symm.trans h01)
        | exact Bool.noConfusion (hij.symm.trans (hs01.symm.trans h01))
        | exact Bool.noConfusion (hij.symm.trans h02)
        | exact Bool.noConfusion (hij.symm.trans (hs02.symm.trans h02))
        | exact Bool.noConfusion (hij.symm.trans h12)
        | exact Bool.noConfusion (hij.symm.trans (hs12.symm.trans h12)))
      (fun _ _ h ↦ by subst h; rfl) Function.surjective_id
  · exact hsep (fun i : Fin 3 ↦ if i = 0 then (0 : Fin 2) else 1)
      (fun i j hij ↦ by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        all_goals
          first
          | rfl
          | exact Bool.noConfusion (hij.symm.trans h01)
          | exact Bool.noConfusion (hij.symm.trans (hs01.symm.trans h01))
          | exact Bool.noConfusion (hij.symm.trans h02)
          | exact Bool.noConfusion (hij.symm.trans (hs02.symm.trans h02)))
      (fun x y h ↦ by
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact hlink 1 2 h12 | exact (hlink 1 2 h12).symm | (simp at h))
      (fun c ↦ by fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  · exact hsep (fun i : Fin 3 ↦ if i = 1 then (1 : Fin 2) else 0)
      (fun i j hij ↦ by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        all_goals
          first
          | rfl
          | exact Bool.noConfusion (hij.symm.trans h01)
          | exact Bool.noConfusion (hij.symm.trans (hs01.symm.trans h01))
          | exact Bool.noConfusion (hij.symm.trans h12)
          | exact Bool.noConfusion (hij.symm.trans (hs12.symm.trans h12)))
      (fun x y h ↦ by
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact hlink 0 2 h02 | exact (hlink 0 2 h02).symm | (simp at h))
      (fun c ↦ by fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  · exact hsep (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)
      (fun x y _ ↦ by
        have e02 := hlink 0 2 h02; have e12 := hlink 1 2 h12
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact e02 | exact e02.symm | exact e12 | exact e12.symm |
            exact e02.trans e12.symm | exact e12.trans e02.symm)
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  · exact hsep (fun i : Fin 3 ↦ if i = 2 then (1 : Fin 2) else 0)
      (fun i j hij ↦ by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        all_goals
          first
          | rfl
          | exact Bool.noConfusion (hij.symm.trans h02)
          | exact Bool.noConfusion (hij.symm.trans (hs02.symm.trans h02))
          | exact Bool.noConfusion (hij.symm.trans h12)
          | exact Bool.noConfusion (hij.symm.trans (hs12.symm.trans h12)))
      (fun x y h ↦ by
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact hlink 0 1 h01 | exact (hlink 0 1 h01).symm | (simp at h))
      (fun c ↦ by fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩])
  · exact hsep (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)
      (fun x y _ ↦ by
        have e01 := hlink 0 1 h01; have e12 := hlink 1 2 h12
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact e01 | exact e01.symm | exact e12 | exact e12.symm |
            exact e01.trans e12 | exact e12.symm.trans e01.symm)
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  · exact hsep (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)
      (fun x y _ ↦ by
        have e01 := hlink 0 1 h01; have e02 := hlink 0 2 h02
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact e01 | exact e01.symm | exact e02 | exact e02.symm |
            exact e01.symm.trans e02 | exact e02.symm.trans e01)
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  · exact hsep (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)
      (fun x y _ ↦ by
        have e01 := hlink 0 1 h01; have e02 := hlink 0 2 h02; have e12 := hlink 1 2 h12
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | rfl | exact e01 | exact e01.symm | exact e02 | exact e02.symm |
            exact e12 | exact e12.symm)
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)

/-! ### 5. Circle-Quotient Table Specification (`checkRep3_spec`) -/

/-- A verified `(k, rep)` table from `checkRep3` faithfully numbers the crossing circles of
`D.CrossingCircle (cubeState S)` as `Fin k`. -/
lemma checkRep3_spec (D : PDCode 3) (hh : D.halfEdge = 1) (ho : ∀ i, D.overPair i = true)
    (S : Finset (Fin 3)) (k : ℕ) (rep : List ℕ)
    (hchk : checkRep3 (edgePairsNat D) (vertexMask3 S) (k, rep) = true) :
    (∀ x : Fin 12, rep.getD x.val 0 < k) ∧
    (∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      rep.getD x.val 0 = rep.getD y.val 0) := by
  classical
  rw [checkRep3_def] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨_, hprop⟩, hsurj⟩, hk_eq⟩ := hchk
  have hlt : ∀ x : Fin 12, rep.getD x.val 0 < k := fun x ↦ (hprop x.val x.isLt).1.1
  have hedge : ∀ x : Fin 12, rep.getD (D.edgePair.val x).val 0 = rep.getD x.val 0 := fun x ↦ by
    have h := (hprop x.val x.isLt).1.2
    rwa [pairLookupNat_edgePairsNat] at h
  have hsmooth : ∀ x : Fin 12,
      rep.getD (D.smoothingTurn (D.smoothingChoice (cubeState S)) x).val 0 = rep.getD x.val 0 := by
    intro x
    have h := (hprop x.val x.isLt).2
    have hst : (D.smoothingTurn (D.smoothingChoice (cubeState S)) x).val =
        smoothTurn3Nat (vertexMask3 S) x.val := by
      rw [smoothingTurn_val_eq D hh, smoothTurn3Nat_def]
      have hsc : ∀ i : Fin 3,
          D.smoothingChoice (cubeState S) i = !(vertexMask3 S).testBit i.val := by
        intro i; rw [vertexMask3_testBit]
        by_cases hi : i ∈ S
        · rw [D.smoothingChoice_of_false (by simp [cubeState_apply, hi]), ho i]; simp [hi]
        · rw [D.smoothingChoice_of_true (by simp [cubeState_apply, hi]), ho i]; simp [hi]
      rw [hsc]
    rwa [← hst] at h
  let f : D.CrossingCircle (cubeState S) → Fin k :=
    Quotient.lift (fun x : Fin 12 ↦ ⟨rep.getD x.val 0, hlt x⟩) (fun x y hxy ↦ by
      induction hxy with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact Fin.ext (hedge a).symm
        · exact Fin.ext (hsmooth a).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  have hf_surj : Function.Surjective f := by
    intro c
    obtain ⟨x, hx12, hrx⟩ := hsurj c.val c.isLt
    exact ⟨⟦⟨x, hx12⟩⟧, Fin.ext hrx⟩
  have hcard : Fintype.card (D.CrossingCircle (cubeState S)) = k := by
    have h2 := D.two_mul_card_crossingCircle (cubeState S)
    rw [orbitCount_eq_orbitCountNat (D.statePerm (cubeState S))
        (statePerm3Nat (edgePairsNat D) (vertexMask3 S))
        (fun x ↦ (statePerm3_val_eq D hh ho S x).symm)] at h2
    change 2 * Fintype.card (D.CrossingCircle (cubeState S)) =
      orbitCountNat 12 (statePerm3Nat (edgePairsNat D) (vertexMask3 S)) at h2
    omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨hf_surj, by rw [hcard, Fintype.card_fin]⟩
  refine ⟨hlt, fun x y ↦ ?_⟩
  constructor
  · intro hxy; exact congrArg Fin.val (congrArg f hxy)
  · intro hxy; exact hf_bij.1 (Fin.ext hxy)

end PaperLib.KhovanovHomotopy
