module

public import PaperLib.Combinatorics.BlockDesign.QuadrupleSubTwo

/-!
# The `12t + 2 ↦ 36t + 2` Product-Group Construction for Steiner Quadruple Systems

Product-group `v ↦ 3 * v - 4` construction sending `v = 12 * t + 2` (`t = s + 2 ≥ 2`) to
`3 * v - 4 = 36 * t + 2` on `Fin 2 ⊕ ((ZMod (2 * t) × (ZMod 3 × ZMod 2)) × ZMod 3)`, proved
completely under standard Lean axioms using:

1. **Oriented Even-Graph `1`-Factors (`Finset.orientedEvenPairs`)**:
   canonical orientation of the edges of `Finset.circleOneFactor` transported to
   `ZMod (2 * (n + 1))`, enabling `ZMod 3`-step inflation into `3 * (m - 1)` spanning `1`-factors on
   same-`ZMod 2` fibers of `ZMod m × (ZMod 3 × ZMod 2)`.
2. **Product-Group Shift-Coset Pairing (`miraclePairNat`)**:
   wrap-free bijection pairing `2 * (m - 1)` nonzero bipartite shifts in
   `(ZMod m \ {0}) × ZMod 3` with all `6 * (m - 1)` cosets `(sa, sy, ε)` having `sa ≠ 0`.
3. **Inflated `CQS(6³ : 2)` Gadget + Residual `1`-Factors (`Finset.sqsSubFourProdBlocks`)**:
   combines `3` level copies of `SQS(12 * t + 2)`, `2` `U`-coset families at `(0, (0, 0))` and
   `(0, (0, 1))`, the `171 * m²` inflated `CQS(6³ : 2)` blocks (`Finset.cqs211Quads` and
   `Finset.cqs22Quads`), the paired bipartite shift-coset blocks, and the `4 * (m - 1)` residual
   spanning `1`-factors to yield `Finset.exists_isSteinerQuadruple_twelve_mul_add_two_triple`.

## Main declarations

- `Finset.exists_isSteinerQuadruple_twelve_mul_add_two_triple`: existence transfer from
  `Fin (12 * (s + 2) + 2)` to `Fin (36 * (s + 2) + 2)`.
-/

@[expose] public section

namespace Finset

open PaperLib.BlockDesign

section SubFourProductConstruction

private lemma zmod2_dich : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide

private lemma zmod3_dich : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma zmod2_neg_self : ∀ e : ZMod 2, -e = e := by decide

/-! ### Part 1: Oriented Even `1`-Factor Pairs and Inflated Same-Side `1`-Factors -/

private noncomputable def orientedEvenPairs (n : ℕ) (r : Fin (2 * n + 1)) :
    Finset (ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) :=
  let eqv := optionZModOddEquivZModEven n
  let r₀ : ZMod (2 * n + 1) := (r.1 : ZMod (2 * n + 1))
  insert (eqv none, eqv (some r₀))
    ((univ : Finset (Fin n)).image fun d ↦
      (eqv (some (r₀ - ((d.1 + 1 : ℕ) : ZMod (2 * n + 1)))),
       eqv (some (r₀ + ((d.1 + 1 : ℕ) : ZMod (2 * n + 1))))))

private lemma card_orientedEvenPairs_le (n : ℕ) (r : Fin (2 * n + 1)) :
    #(orientedEvenPairs n r) ≤ n + 1 := by
  dsimp only [orientedEvenPairs]
  calc #(insert _ ((univ : Finset (Fin n)).image _))
      ≤ #((univ : Finset (Fin n)).image _) + 1 := card_insert_le _ _
    _ ≤ #(univ : Finset (Fin n)) + 1 := Nat.add_le_add_right card_image_le 1
    _ = n + 1 := by simp

private lemma odd_two_mul_inv (n : ℕ) :
    (2 : ZMod (2 * n + 1)) * ((n + 1 : ℕ) : ZMod (2 * n + 1)) = 1 := by
  have hn : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  have hc := congrArg (Nat.cast (R := ZMod (2 * n + 1))) hn
  simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hc

private lemma odd_exists_step {n : ℕ} {δ : ZMod (2 * n + 1)} (hδ0 : δ ≠ 0) :
    ∃ d : Fin n, ((d.1 + 1 : ℕ) : ZMod (2 * n + 1)) = δ ∨
      ((d.1 + 1 : ℕ) : ZMod (2 * n + 1)) = -δ := by
  have hpos : 0 < δ.val := Nat.pos_of_ne_zero fun hv ↦ hδ0 ((ZMod.val_eq_zero δ).mp hv)
  have hlt : δ.val < 2 * n + 1 := δ.val_lt
  by_cases hle : δ.val ≤ n
  · refine ⟨⟨δ.val - 1, by omega⟩, Or.inl ?_⟩
    have h1 : δ.val - 1 + 1 = δ.val := by omega
    rw [h1, ZMod.natCast_zmod_val]
  · let k := 2 * n + 1 - δ.val
    refine ⟨⟨k - 1, by omega⟩, Or.inr ?_⟩
    have h1 : k - 1 + 1 = k := by dsimp only [k]; omega
    have hsum : k + δ.val = 2 * n + 1 := by dsimp only [k]; omega
    have hc : (k : ZMod (2 * n + 1)) + δ = 0 := by
      rw [← ZMod.natCast_zmod_val δ, ← Nat.cast_add, hsum, ZMod.natCast_self]
    rw [h1, add_eq_zero_iff_eq_neg.mp hc]

private lemma orientedEvenPairs_ne {n : ℕ} {r : Fin (2 * n + 1)}
    {ab : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))} (h : ab ∈ orientedEvenPairs n r) :
    ab.1 ≠ ab.2 := by
  dsimp only [orientedEvenPairs] at h
  rw [mem_insert] at h
  rcases h with rfl | hch
  · exact (optionZModOddEquivZModEven n).injective.ne (Option.some_ne_none _).symm
  · rcases mem_image.mp hch with ⟨d, _, rfl⟩
    refine (optionZModOddEquivZModEven n).injective.ne ((Option.some_injective _).ne ?_)
    intro heq
    let step : ZMod (2 * n + 1) := ((d.1 + 1 : ℕ) : ZMod (2 * n + 1))
    have h2step : (2 : ZMod (2 * n + 1)) * step = 0 := by
      calc (2 : ZMod (2 * n + 1)) * step
          = ((r.1 : ZMod (2 * n + 1)) + step) - ((r.1 : ZMod (2 * n + 1)) - step) := by ring
        _ = 0 := sub_eq_zero.mpr heq.symm
    have hstep0 : step = 0 := by
      calc step = ((n + 1 : ℕ) : ZMod (2 * n + 1)) * ((2 : ZMod (2 * n + 1)) * step) := by
            rw [← mul_assoc, mul_comm _ 2, odd_two_mul_inv n, one_mul]
        _ = 0 := by rw [h2step, mul_zero]
    have hv := congrArg ZMod.val hstep0
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by have := d.2; omega)] at hv
    omega

private lemma exists_orientedEvenPairs_of_point (n : ℕ) (r : Fin (2 * n + 1))
    (x : ZMod (2 * (n + 1))) :
    ∃ ab ∈ orientedEvenPairs n r, x = ab.1 ∨ x = ab.2 := by
  let eqv := optionZModOddEquivZModEven n
  let r₀ : ZMod (2 * n + 1) := (r.1 : ZMod (2 * n + 1))
  cases hp : eqv.symm x with
  | none =>
    exact ⟨(eqv none, eqv (some r₀)), mem_insert_self _ _,
      Or.inl ((eqv.apply_symm_apply x).symm.trans (congrArg eqv hp))⟩
  | some u =>
    by_cases hur : u = r₀
    · exact ⟨(eqv none, eqv (some r₀)), mem_insert_self _ _,
        Or.inr ((eqv.apply_symm_apply x).symm.trans (congrArg eqv (hp.trans (congrArg some hur))))⟩
    · obtain ⟨d, hd | hd⟩ := odd_exists_step (sub_ne_zero.mpr hur)
      · refine ⟨(eqv (some (r₀ - ((d.1 + 1 : ℕ) : _))), eqv (some (r₀ + ((d.1 + 1 : ℕ) : _)))),
          mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ d, rfl⟩), Or.inr ?_⟩
        have hu : r₀ + (u - r₀) = u := by ring
        rw [hd, hu]
        exact (eqv.apply_symm_apply x).symm.trans (congrArg eqv hp)
      · refine ⟨(eqv (some (r₀ - ((d.1 + 1 : ℕ) : _))), eqv (some (r₀ + ((d.1 + 1 : ℕ) : _)))),
          mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ d, rfl⟩), Or.inl ?_⟩
        have hu : r₀ - -(u - r₀) = u := by ring
        rw [hd, hu]
        exact (eqv.apply_symm_apply x).symm.trans (congrArg eqv hp)

private lemma exists_orientedEvenPairs_of_ne {n : ℕ} {x y : ZMod (2 * (n + 1))} (hxy : x ≠ y) :
    ∃ r : Fin (2 * n + 1),
      (x, y) ∈ orientedEvenPairs n r ∨ (y, x) ∈ orientedEvenPairs n r := by
  let eqv := optionZModOddEquivZModEven n
  have hne : eqv.symm x ≠ eqv.symm y := eqv.symm.injective.ne hxy
  have mk_fin : ∀ z : ZMod (2 * n + 1), (((⟨z.val, z.val_lt⟩ : Fin (2 * n + 1)).1 : ℕ) :
      ZMod (2 * n + 1)) = z := fun z ↦ ZMod.natCast_zmod_val z
  cases hx : eqv.symm x with
  | none =>
    cases hy : eqv.symm y with
    | none => exact absurd (hx.trans hy.symm) hne
    | some v =>
      refine ⟨⟨v.val, v.val_lt⟩, Or.inl ?_⟩
      have hx' : x = eqv none := (eqv.apply_symm_apply x).symm.trans (congrArg eqv hx)
      have hy' : y = eqv (some v) := (eqv.apply_symm_apply y).symm.trans (congrArg eqv hy)
      rw [hx', hy']
      dsimp only [orientedEvenPairs]
      rw [mk_fin v]
      exact mem_insert_self _ _
  | some u =>
    cases hy : eqv.symm y with
    | none =>
      refine ⟨⟨u.val, u.val_lt⟩, Or.inr ?_⟩
      have hx' : x = eqv (some u) := (eqv.apply_symm_apply x).symm.trans (congrArg eqv hx)
      have hy' : y = eqv none := (eqv.apply_symm_apply y).symm.trans (congrArg eqv hy)
      rw [hx', hy']
      dsimp only [orientedEvenPairs]
      rw [mk_fin u]
      exact mem_insert_self _ _
    | some v =>
      have huv : u ≠ v := fun h ↦ hne (hx.trans (congrArg some h |>.trans hy.symm))
      let inv2 : ZMod (2 * n + 1) := ((n + 1 : ℕ) : ZMod (2 * n + 1))
      let z := inv2 * (u + v)
      let δ := inv2 * (v - u)
      have hzu : z - δ = u := by
        calc z - δ = (2 * inv2) * u := by dsimp only [z, δ]; ring
          _ = u := by rw [odd_two_mul_inv n, one_mul]
      have hzv : z + δ = v := by
        calc z + δ = (2 * inv2) * v := by dsimp only [z, δ]; ring
          _ = v := by rw [odd_two_mul_inv n, one_mul]
      have hδ0 : δ ≠ 0 := fun h0 ↦ huv (by rw [← hzu, ← hzv, h0, sub_zero, add_zero])
      have hx' : x = eqv (some u) := (eqv.apply_symm_apply x).symm.trans (congrArg eqv hx)
      have hy' : y = eqv (some v) := (eqv.apply_symm_apply y).symm.trans (congrArg eqv hy)
      obtain ⟨d, hd | hd⟩ := odd_exists_step hδ0
      · refine ⟨⟨z.val, z.val_lt⟩, Or.inl ?_⟩
        rw [hx', hy']
        dsimp only [orientedEvenPairs]
        rw [mk_fin z]
        exact mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ d, by rw [hd, hzu, hzv]⟩)
      · refine ⟨⟨z.val, z.val_lt⟩, Or.inr ?_⟩
        rw [hx', hy']
        dsimp only [orientedEvenPairs]
        rw [mk_fin z]
        refine mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ d, ?_⟩)
        rw [hd, sub_neg_eq_add, ← sub_eq_add_neg, hzv, hzu]

private noncomputable def subFourSameFactor (n : ℕ) (r : Fin (2 * n + 1)) (dy : ZMod 3) :
    Finset (Finset (ZMod (2 * (n + 1)) × (ZMod 3 × ZMod 2))) :=
  ((orientedEvenPairs n r) ×ˢ (univ : Finset (ZMod 3 × ZMod 2))).image fun abye ↦
    {(abye.1.1, (abye.2.1, abye.2.2)), (abye.1.2, (abye.2.1 + dy, abye.2.2))}

private lemma subFourSameFactor_props (n : ℕ) (r : Fin (2 * n + 1)) (dy : ZMod 3) :
    #(subFourSameFactor n r dy) ≤ 6 * (n + 1) ∧
      (∀ e ∈ subFourSameFactor n r dy, #e = 2) ∧
      (∀ w : ZMod (2 * (n + 1)) × (ZMod 3 × ZMod 2), ∃ e ∈ subFourSameFactor n r dy, w ∈ e) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [subFourSameFactor]
    calc #(((orientedEvenPairs n r) ×ˢ (univ : Finset (ZMod 3 × ZMod 2))).image _)
        ≤ #((orientedEvenPairs n r) ×ˢ (univ : Finset (ZMod 3 × ZMod 2))) := card_image_le
      _ = #(orientedEvenPairs n r) * 6 := by
          rw [card_product, card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
      _ ≤ (n + 1) * 6 := Nat.mul_le_mul_right 6 (card_orientedEvenPairs_le n r)
      _ = 6 * (n + 1) := by ring
  · intro e he
    rcases mem_image.mp he with ⟨⟨ab, ye⟩, hmem, rfl⟩
    have hne := orientedEvenPairs_ne (mem_product.mp hmem).1
    exact card_pair fun h ↦ hne (congrArg Prod.fst h)
  · rintro ⟨x, y, eps⟩
    obtain ⟨ab, hab, hxab⟩ := exists_orientedEvenPairs_of_point n r x
    rcases hxab with rfl | rfl
    · exact ⟨{(ab.1, (y, eps)), (ab.2, (y + dy, eps))},
        mem_image.mpr ⟨(ab, (y, eps)), mem_product.mpr ⟨hab, mem_univ _⟩, rfl⟩, by simp⟩
    · refine ⟨{(ab.1, (y - dy, eps)), (ab.2, (y - dy + dy, eps))},
        mem_image.mpr ⟨(ab, (y - dy, eps)), mem_product.mpr ⟨hab, mem_univ _⟩, rfl⟩, ?_⟩
      simp [sub_add_cancel]

/-! ### Part 2: Product-Group Shift-Coset Pairing (`miraclePairNat`) -/

private structure MiracleShiftData where
  ca : ℕ
  cy : ℕ
  sa : ℕ
  posSgn : Bool
  ta : ℕ

private def miraclePairNat (s : ℕ) (r₀ : Fin (2 * (s + 1) + 1)) : MiracleShiftData :=
  let n := s + 1
  let r := r₀.1 + 1
  if r₀.1 < 2 * n then
    let cy := if r ≤ n then 0 else 1
    let q := 2 * n - r
    let a := q / 2
    if q % 2 = 0 then
      { ca := r, cy := cy, sa := 2 * n + 1 - a, posSgn := false, ta := 1 + a }
    else
      { ca := r, cy := cy, sa := 2 + a, posSgn := true, ta := 2 * n + 1 - a }
  else
    { ca := n, cy := 1, sa := 1, posSgn := true, ta := n + 1 }

private lemma miraclePairNat_bounds (s : ℕ) (r₀ : Fin (2 * (s + 1) + 1)) :
    let n := s + 1
    let d := miraclePairNat s r₀
    1 ≤ d.ca ∧ d.ca ≤ 2 * n + 1 ∧ (d.cy = 0 ∨ d.cy = 1) ∧
      1 ≤ d.sa ∧ d.sa ≤ 2 * n + 1 ∧ 1 ≤ d.ta ∧ d.ta ≤ 2 * n + 1 ∧
      (if d.posSgn then d.sa + d.ca = d.ta else d.ta + d.ca = d.sa) := by
  have hr := r₀.2
  dsimp only
  dsimp only [miraclePairNat]
  by_cases hlt : r₀.1 < 2 * (s + 1)
  · simp only [hlt, ↓reduceIte]
    by_cases hmod : (2 * (s + 1) - (r₀.1 + 1)) % 2 = 0
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
      by_cases hcy : r₀.1 + 1 ≤ s + 1 <;> simp [hcy]
    · simp only [hmod, ↓reduceIte]
      refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
      by_cases hcy : r₀.1 + 1 ≤ s + 1 <;> simp [hcy]
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega, Or.inr trivial, by omega, by omega, by omega, by omega, by omega⟩

private lemma exists_miraclePairNat_sa (s : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * (s + 1) + 1) :
    ∃ r₀ : Fin (2 * (s + 1) + 1), (miraclePairNat s r₀).sa = k := by
  by_cases h1 : k = 1
  · subst h1
    refine ⟨⟨2 * (s + 1), by omega⟩, ?_⟩
    simp [miraclePairNat]
  · by_cases hle : k ≤ (s + 1) + 1
    · let a := k - 2
      let q := 2 * a + 1
      let r₀ : Fin (2 * (s + 1) + 1) := ⟨2 * (s + 1) - q - 1, by omega⟩
      refine ⟨r₀, ?_⟩
      have hlt : r₀.1 < 2 * (s + 1) := by dsimp only [r₀, q, a]; omega
      have hq : 2 * (s + 1) - (r₀.1 + 1) = q := by dsimp only [r₀, q, a]; omega
      have hmod : q % 2 = 1 := by dsimp only [q]; omega
      have hdiv : q / 2 = a := by dsimp only [q]; omega
      dsimp only [miraclePairNat]
      simp only [hlt, hq, hmod, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, hdiv]
      omega
    · let a := 2 * (s + 1) + 1 - k
      let q := 2 * a
      let r₀ : Fin (2 * (s + 1) + 1) := ⟨2 * (s + 1) - q - 1, by omega⟩
      refine ⟨r₀, ?_⟩
      have hlt : r₀.1 < 2 * (s + 1) := by dsimp only [r₀, q, a]; omega
      have hq : 2 * (s + 1) - (r₀.1 + 1) = q := by dsimp only [r₀, q, a]; omega
      have hmod : q % 2 = 0 := by dsimp only [q]; omega
      have hdiv : q / 2 = a := by dsimp only [q]; omega
      dsimp only [miraclePairNat]
      simp only [hlt, hq, hmod, ↓reduceIte, hdiv]
      omega

private lemma exists_miraclePairNat_ta (s : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * (s + 1) + 1) :
    ∃ r₀ : Fin (2 * (s + 1) + 1), (miraclePairNat s r₀).ta = k := by
  by_cases hle : k ≤ s + 1
  · let a := k - 1
    let q := 2 * a
    let r₀ : Fin (2 * (s + 1) + 1) := ⟨2 * (s + 1) - q - 1, by omega⟩
    refine ⟨r₀, ?_⟩
    have hlt : r₀.1 < 2 * (s + 1) := by dsimp only [r₀, q, a]; omega
    have hq : 2 * (s + 1) - (r₀.1 + 1) = q := by dsimp only [r₀, q, a]; omega
    have hmod : q % 2 = 0 := by dsimp only [q]; omega
    have hdiv : q / 2 = a := by dsimp only [q]; omega
    dsimp only [miraclePairNat]
    simp only [hlt, hq, hmod, ↓reduceIte, hdiv]
    omega
  · by_cases hmid : k = (s + 1) + 1
    · subst hmid
      refine ⟨⟨2 * (s + 1), by omega⟩, ?_⟩
      simp [miraclePairNat]
    · let a := 2 * (s + 1) + 1 - k
      let q := 2 * a + 1
      let r₀ : Fin (2 * (s + 1) + 1) := ⟨2 * (s + 1) - q - 1, by omega⟩
      refine ⟨r₀, ?_⟩
      have hlt : r₀.1 < 2 * (s + 1) := by dsimp only [r₀, q, a]; omega
      have hq : 2 * (s + 1) - (r₀.1 + 1) = q := by dsimp only [r₀, q, a]; omega
      have hmod : q % 2 = 1 := by dsimp only [q]; omega
      have hdiv : q / 2 = a := by dsimp only [q]; omega
      dsimp only [miraclePairNat]
      simp only [hlt, hq, hmod, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, hdiv]
      omega

private def miracleSignedShift (s : ℕ) (rb : Fin (2 * (s + 1) + 1) × Bool) :
    ZMod (2 * (s + 1 + 1)) × ZMod 3 :=
  let d := miraclePairNat s rb.1
  if rb.2 then
    ((d.ca : ZMod (2 * (s + 1 + 1))), (d.cy : ZMod 3))
  else
    (-(d.ca : ZMod (2 * (s + 1 + 1))), -(d.cy : ZMod 3))

private def subFourUsedShifts (s : ℕ) : Finset (ZMod (2 * (s + 1 + 1)) × ZMod 3) :=
  (univ : Finset (Fin (2 * (s + 1) + 1) × Bool)).image (miracleSignedShift s)

private lemma miracleSignedShift_injective_and_fst_ne_zero (s : ℕ) :
    Function.Injective (miracleSignedShift s) ∧
      ∀ rb, (miracleSignedShift s rb).1 ≠ 0 := by
  let m := 2 * (s + 1 + 1)
  have hca_eq : ∀ r₀ : Fin (2 * (s + 1) + 1),
      (miraclePairNat s r₀).ca = if r₀.1 < 2 * (s + 1) then r₀.1 + 1 else s + 1 := by
    intro r₀
    dsimp only [miraclePairNat]
    by_cases hlt : r₀.1 < 2 * (s + 1)
    · simp only [hlt, ↓reduceIte]; split_ifs <;> rfl
    · simp only [hlt, ↓reduceIte]
  have hcy_eq : ∀ r₀ : Fin (2 * (s + 1) + 1),
      (miraclePairNat s r₀).cy = if r₀.1 + 1 ≤ s + 1 then 0 else 1 := by
    intro r₀
    have hr := r₀.2
    dsimp only [miraclePairNat]
    by_cases hlt : r₀.1 < 2 * (s + 1)
    · simp only [hlt, ↓reduceIte]; split_ifs <;> rfl
    · have hgt : ¬ (r₀.1 + 1 ≤ s + 1) := by omega
      simp only [hlt, hgt, ↓reduceIte]
  have val_pair : ∀ (r₀ : Fin (2 * (s + 1) + 1)) (sgn : Bool),
      (miracleSignedShift s (r₀, sgn)).1.val =
          (if sgn then (miraclePairNat s r₀).ca else (2 * s + 4) - (miraclePairNat s r₀).ca) ∧
        (miracleSignedShift s (r₀, sgn)).2.val =
          (if r₀.1 + 1 ≤ s + 1 then 0 else if sgn then 1 else 2) := by
    intro r₀ sgn
    have hb := miraclePairNat_bounds s r₀
    have hcy := hcy_eq r₀
    dsimp only at hb
    cases sgn
    · simp only [miracleSignedShift, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · have hsum : ((2 * s + 4) - (miraclePairNat s r₀).ca) + (miraclePairNat s r₀).ca = m := by
          dsimp only [m]; omega
        have hc : ((((2 * s + 4) - (miraclePairNat s r₀).ca : ℕ) : ZMod m)) +
            ((miraclePairNat s r₀).ca : ZMod m) = 0 := by
          rw [← Nat.cast_add, hsum, ZMod.natCast_self]
        rw [← add_eq_zero_iff_eq_neg.mp hc]
        exact ZMod.val_natCast_of_lt (by omega)
      · rw [hcy]
        by_cases hle : r₀.1 + 1 ≤ s + 1 <;> simp only [hle, ↓reduceIte] <;> decide
    · simp only [miracleSignedShift, ↓reduceIte]
      refine ⟨ZMod.val_natCast_of_lt (by omega), ?_⟩
      rw [hcy]
      by_cases hle : r₀.1 + 1 ≤ s + 1 <;> simp only [hle, ↓reduceIte] <;> decide
  refine ⟨?_, ?_⟩
  · rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ heq
    have heq1 : (miracleSignedShift s (r₁, b₁)).1.val = (miracleSignedShift s (r₂, b₂)).1.val :=
      congrArg (fun p ↦ p.1.val) heq
    have heq2 : (miracleSignedShift s (r₁, b₁)).2.val = (miracleSignedShift s (r₂, b₂)).2.val :=
      congrArg (fun p ↦ p.2.val) heq
    rw [(val_pair r₁ b₁).1, (val_pair r₂ b₂).1, hca_eq r₁, hca_eq r₂] at heq1
    rw [(val_pair r₁ b₁).2, (val_pair r₂ b₂).2] at heq2
    have hr1 := r₁.2
    have hr2 := r₂.2
    cases b₁ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at heq1 heq2
    · exact congrArg (fun r ↦ (r, false)) (Fin.ext (by split_ifs at heq1 heq2 <;> omega))
    · split_ifs at heq1 heq2 <;> omega
    · split_ifs at heq1 heq2 <;> omega
    · exact congrArg (fun r ↦ (r, true)) (Fin.ext (by split_ifs at heq1 heq2 <;> omega))
  · rintro ⟨r₀, sgn⟩ h0
    have hv := (val_pair r₀ sgn).1
    have hb := miraclePairNat_bounds s r₀
    dsimp only at hb
    rw [h0, ZMod.val_zero] at hv
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;> omega

private def subFourBipFactor (s : ℕ) (c : ZMod (2 * (s + 1 + 1)) × ZMod 3) :
    Finset (Finset (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))) :=
  (univ : Finset (ZMod (2 * (s + 1 + 1)) × ZMod 3)).image fun ay ↦
    {(ay.1, (ay.2, 0)), (ay.1 + c.1, (ay.2 + c.2, 1))}

private lemma subFourBipFactor_props (s : ℕ) (c : ZMod (2 * (s + 1 + 1)) × ZMod 3) :
    #(subFourBipFactor s c) ≤ 6 * (s + 2) ∧
      (∀ e ∈ subFourBipFactor s c, #e = 2) ∧
      (∀ w : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2), ∃ e ∈ subFourBipFactor s c, w ∈ e) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [subFourBipFactor]
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
    omega
  · intro e he
    rcases mem_image.mp he with ⟨ay, _, rfl⟩
    exact card_pair (by simp [(by decide : (0 : ZMod 2) ≠ 1)])
  · rintro ⟨a, y, eps⟩
    rcases zmod2_dich eps with rfl | rfl
    · exact ⟨{(a, (y, 0)), (a + c.1, (y + c.2, 1))},
        mem_image.mpr ⟨(a, y), mem_univ _, rfl⟩, by simp⟩
    · refine ⟨{(a - c.1, (y - c.2, 0)), (a - c.1 + c.1, (y - c.2 + c.2, 1))},
        mem_image.mpr ⟨(a - c.1, y - c.2), mem_univ _, rfl⟩, ?_⟩
      simp [sub_add_cancel]

private noncomputable def subFourRemFactors (s : ℕ) :
    Finset (Finset (Finset (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)))) :=
  let n := s + 1
  let m := 2 * (s + 1 + 1)
  let remBip := (((univ : Finset (ZMod m)).erase 0) ×ˢ (univ : Finset (ZMod 3))) \
    subFourUsedShifts s
  ((univ : Finset (Fin (2 * n + 1) × ZMod 3)).image fun rdy ↦
    subFourSameFactor n rdy.1 rdy.2) ∪
    (remBip.image (subFourBipFactor s))

private lemma subFourRemFactors_props (s : ℕ) :
    let m := 2 * (s + 1 + 1)
    #(subFourRemFactors s) ≤ 4 * (m - 1) ∧
      (∀ F ∈ subFourRemFactors s, #F ≤ 3 * m) ∧
      (∀ F ∈ subFourRemFactors s, ∀ e ∈ F, #e = 2) ∧
      (∀ F ∈ subFourRemFactors s,
        ∀ w : ZMod m × (ZMod 3 × ZMod 2), ∃ e ∈ F, w ∈ e) := by
  let n := s + 1
  let m := 2 * (s + 1 + 1)
  obtain ⟨hinj, hne0⟩ := miracleSignedShift_injective_and_fst_ne_zero s
  have hsub : subFourUsedShifts s ⊆
      ((univ : Finset (ZMod m)).erase 0) ×ˢ (univ : Finset (ZMod 3)) := by
    intro c hc
    rcases mem_image.mp hc with ⟨rb, _, rfl⟩
    exact mem_product.mpr ⟨mem_erase.mpr ⟨hne0 rb, mem_univ _⟩, mem_univ _⟩
  have hused_card : #(subFourUsedShifts s) = 2 * (2 * n + 1) := by
    rw [subFourUsedShifts, card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    dsimp only [n]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [subFourRemFactors]
    have hrem : #((((univ : Finset (ZMod m)).erase 0) ×ˢ (univ : Finset (ZMod 3))) \
        subFourUsedShifts s) = 2 * n + 1 := by
      rw [card_sdiff_of_subset hsub, card_product, card_erase_of_mem (mem_univ 0), card_univ,
        ZMod.card, card_univ, ZMod.card, hused_card]
      dsimp only [m, n]; omega
    calc #(((univ : Finset (Fin (2 * n + 1) × ZMod 3)).image _) ∪ _)
        ≤ #((univ : Finset (Fin (2 * n + 1) × ZMod 3)).image _) + #(_ : Finset _) :=
          card_union_le _ _
      _ ≤ #(univ : Finset (Fin (2 * n + 1) × ZMod 3)) + (2 * n + 1) :=
          add_le_add card_image_le (card_image_le.trans hrem.le)
      _ = (2 * n + 1) * 3 + (2 * n + 1) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      _ ≤ 4 * (m - 1) := by dsimp only [m, n]; omega
  · intro F hF
    dsimp only [subFourRemFactors] at hF
    rw [mem_union] at hF
    rcases hF with hsame | hbip
    · rcases mem_image.mp hsame with ⟨⟨r, dy⟩, _, rfl⟩
      exact (subFourSameFactor_props n r dy).1.trans (by dsimp only [m, n]; omega)
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (subFourBipFactor_props s c).1.trans (by omega)
  · intro F hF e he
    dsimp only [subFourRemFactors] at hF
    rw [mem_union] at hF
    rcases hF with hsame | hbip
    · rcases mem_image.mp hsame with ⟨⟨r, dy⟩, _, rfl⟩
      exact (subFourSameFactor_props n r dy).2.1 e he
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (subFourBipFactor_props s c).2.1 e he
  · intro F hF w
    dsimp only [subFourRemFactors] at hF
    rw [mem_union] at hF
    rcases hF with hsame | hbip
    · rcases mem_image.mp hsame with ⟨⟨r, dy⟩, _, rfl⟩
      exact (subFourSameFactor_props n r dy).2.2 w
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (subFourBipFactor_props s c).2.2 w

/-! ### Part 3: Block Family `sqsSubFourProdBlocks` and `SQS(36 * (s + 2) + 2)` Proof -/

private def subFourLevelEmb (s : ℕ) (i : ZMod 3) :
    Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) ↪
      Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3) where
  toFun
    | Sum.inl u => Sum.inl u
    | Sum.inr w => Sum.inr (w, i)
  inj'
    | Sum.inl _, Sum.inl _, hxy => congrArg Sum.inl (Sum.inl.inj hxy)
    | Sum.inl _, Sum.inr _, hxy => nomatch hxy
    | Sum.inr _, Sum.inl _, hxy => nomatch hxy
    | Sum.inr _, Sum.inr _, hxy => congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj hxy)).1

private def subFourCosetB1 (s : ℕ) (ir : Fin 3 × Fin (2 * (s + 1) + 1))
    (ayw : (ZMod (2 * (s + 1 + 1)) × ZMod 3) × (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))) :
    Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3)) :=
  let m := 2 * (s + 1 + 1)
  let d := miraclePairNat s ir.2
  let i : ZMod 3 := (ir.1.1 : ZMod 3)
  let sa : ZMod m := (d.sa : ZMod m)
  let sy : ZMod 3 := i
  let c1a : ZMod m := if d.posSgn then (d.ca : ZMod m) else -(d.ca : ZMod m)
  let c1y : ZMod 3 := if d.posSgn then (d.cy : ZMod 3) else -(d.cy : ZMod 3)
  let a := ayw.1.1
  let y := ayw.1.2
  let a₁ := ayw.2.1
  let y₁ := ayw.2.2.1
  let e₁ := ayw.2.2.2
  {Sum.inr ((a, (y, 0)), i), Sum.inr ((a + c1a, (y + c1y, 1)), i),
   Sum.inr ((a₁, (y₁, e₁)), i + 1), Sum.inr ((sa - a - a₁, (sy - y - y₁, -e₁)), i + 2)}

private def subFourCosetB2 (s : ℕ) (ir : Fin 3 × Fin (2 * (s + 1) + 1))
    (ayw : (ZMod (2 * (s + 1 + 1)) × ZMod 3) × (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))) :
    Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3)) :=
  let m := 2 * (s + 1 + 1)
  let d := miraclePairNat s ir.2
  let i : ZMod 3 := (ir.1.1 : ZMod 3)
  let sa : ZMod m := (d.sa : ZMod m)
  let sy : ZMod 3 := i
  let c1a : ZMod m := if d.posSgn then (d.ca : ZMod m) else -(d.ca : ZMod m)
  let c1y : ZMod 3 := if d.posSgn then (d.cy : ZMod 3) else -(d.cy : ZMod 3)
  let a := ayw.1.1
  let y := ayw.1.2
  let a₁ := ayw.2.1
  let y₁ := ayw.2.2.1
  let e₁ := ayw.2.2.2
  {Sum.inr ((a, (y, 0)), i), Sum.inr ((a - c1a, (y - c1y, 1)), i),
   Sum.inr ((a₁, (y₁, e₁)), i + 1),
   Sum.inr ((sa - (a - c1a) - a₁, (sy - (y - c1y) - y₁, 1 - e₁)), i + 2)}

private def cqs211At (idx : Fin 72) : ZMod 3 × SQSQuad (ZMod 3 × ZMod 2) :=
  cqs211Quads[idx.1]'(idx.2.trans_eq length_cqs211Quads.symm)

private lemma cqs211At_mem (idx : Fin 72) : cqs211At idx ∈ cqs211Quads :=
  List.mem_iff_getElem.mpr ⟨idx.1, idx.2.trans_eq length_cqs211Quads.symm, rfl⟩

private lemma exists_cqs211At {iq : ZMod 3 × SQSQuad (ZMod 3 × ZMod 2)} (hiq : iq ∈ cqs211Quads) :
    ∃ idx : Fin 72, cqs211At idx = iq := by
  rcases List.mem_iff_getElem.mp hiq with ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi.trans_eq length_cqs211Quads⟩, rfl⟩

private def cqs22At (idx : Fin 99) : ZMod 3 × SQSQuad (ZMod 3 × ZMod 2) :=
  cqs22Quads[idx.1]'(idx.2.trans_eq length_cqs22Quads.symm)

private lemma cqs22At_mem (idx : Fin 99) : cqs22At idx ∈ cqs22Quads :=
  List.mem_iff_getElem.mpr ⟨idx.1, idx.2.trans_eq length_cqs22Quads.symm, rfl⟩

private lemma exists_cqs22At {iq : ZMod 3 × SQSQuad (ZMod 3 × ZMod 2)} (hiq : iq ∈ cqs22Quads) :
    ∃ idx : Fin 99, cqs22At idx = iq := by
  rcases List.mem_iff_getElem.mp hiq with ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi.trans_eq length_cqs22Quads⟩, rfl⟩

private noncomputable def sqsSubFourProdBlocks (s : ℕ)
    (B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))))) :
    Finset (Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3))) :=
  let m := 2 * (s + 1 + 1)
  let W := ZMod m × (ZMod 3 × ZMod 2)
  let Out := Fin 2 ⊕ (W × ZMod 3)
  let fam1 := (univ : Finset (ZMod 3)).biUnion fun i ↦
    B₀.image fun β ↦ β.map (subFourLevelEmb s i)
  let fam2 := ((univ : Finset (Fin 2)) ×ˢ ((univ : Finset W) ×ˢ (univ : Finset W))).image
    fun uw ↦
      let u := uw.1
      let w₀ := uw.2.1
      let w₁ := uw.2.2
      ({Sum.inl u, Sum.inr (w₀, 0), Sum.inr (w₁, 1),
        Sum.inr ((-w₀.1 - w₁.1, (-w₀.2.1 - w₁.2.1, (u.1 : ZMod 2) - w₀.2.2 - w₁.2.2)), 2)} :
        Finset Out)
  let fam3_211 := (univ : Finset (Fin 72)).biUnion fun idx ↦
    let iq := cqs211At idx
    ((univ : Finset (ZMod m × ZMod m))).image fun aa ↦
      ({Sum.inr ((aa.1, iq.2.1), iq.1), Sum.inr ((aa.1, iq.2.2.1), iq.1),
        Sum.inr ((aa.2, iq.2.2.2.1), iq.1 + 1),
        Sum.inr ((-aa.1 - aa.2, iq.2.2.2.2), iq.1 + 2)} : Finset Out)
  let fam3_22 := (univ : Finset (Fin 99)).biUnion fun idx ↦
    let iq := cqs22At idx
    ((univ : Finset (ZMod m × ZMod m))).image fun aa ↦
      ({Sum.inr ((aa.1, iq.2.1), iq.1), Sum.inr ((aa.1, iq.2.2.1), iq.1),
        Sum.inr ((aa.2, iq.2.2.2.1), iq.1 + 1),
        Sum.inr ((aa.2, iq.2.2.2.2), iq.1 + 1)} : Finset Out)
  let dom4 := (univ : Finset ((ZMod m × ZMod 3) × W))
  let fam4 := (univ : Finset (Fin 3 × Fin (2 * (s + 1) + 1))).biUnion fun ir ↦
    (dom4.image (subFourCosetB1 s ir)) ∪ (dom4.image (subFourCosetB2 s ir))
  let fam5 := (univ : Finset (ZMod 3)).biUnion fun i ↦
    (subFourRemFactors s).biUnion fun F ↦
      (F ×ˢ F).image fun ee ↦
        (ee.1.image fun p ↦ (Sum.inr (p, i) : Out)) ∪
          (ee.2.image fun q ↦ Sum.inr (q, i + 1))
  fam1 ∪ fam2 ∪ fam3_211 ∪ fam3_22 ∪ fam4 ∪ fam5

private lemma card_block_sqsSubFourProdBlocks (s : ℕ)
    {B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))))}
    (hB₀ : IsSteinerQuadruple (2 + 6 * (2 * (s + 1 + 1))) B₀)
    {γ : Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3))}
    (hγ : γ ∈ sqsSubFourProdBlocks s B₀) : #γ = 4 := by
  have hi_ne : ∀ i : ZMod 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  simp only [sqsSubFourProdBlocks, mem_union] at hγ
  rcases hγ with ((((h1 | h2) | h3a) | h3b) | h4) | h5
  · rcases mem_biUnion.mp h1 with ⟨i, _, hi⟩
    rcases mem_image.mp hi with ⟨β, hβ, rfl⟩
    rw [card_map]
    exact hB₀.card_block hβ
  · rcases mem_image.mp h2 with ⟨⟨u, w₀, w₁⟩, _, rfl⟩
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem, card_pair]
    · simp [(by decide : (1 : ZMod 3) ≠ 2)]
    · simp [(by decide : (0 : ZMod 3) ≠ 1), (by decide : (0 : ZMod 3) ≠ 2)]
  · rcases mem_biUnion.mp h3a with ⟨idx, _, hmem⟩
    rcases mem_image.mp hmem with ⟨aa, _, rfl⟩
    have hne := cqs211Quads_ne (cqs211At_mem idx)
    obtain ⟨h01, h02, h12⟩ := hi_ne (cqs211At idx).1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · simp [h12]
    · simp [h01, h02]
    · simp [hne, h01, h02]
  · rcases mem_biUnion.mp h3b with ⟨idx, _, hmem⟩
    rcases mem_image.mp hmem with ⟨aa, _, rfl⟩
    obtain ⟨hne1, hne2⟩ := cqs22Quads_ne (cqs22At_mem idx)
    obtain ⟨h01, _, _⟩ := hi_ne (cqs22At idx).1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · simp [hne2]
    · simp [h01]
    · simp [hne1, h01]
  · rcases mem_biUnion.mp h4 with ⟨ir, _, hir⟩
    rw [mem_union] at hir
    rcases hir with hb1 | hb2
    · rcases mem_image.mp hb1 with ⟨ayw, _, rfl⟩
      obtain ⟨h01, h02, h12⟩ := hi_ne (ir.1.1 : ZMod 3)
      dsimp only [subFourCosetB1]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · simp [h12]
      · simp [h01, h02]
      · simp [(by decide : (0 : ZMod 2) ≠ 1), h01, h02]
    · rcases mem_image.mp hb2 with ⟨ayw, _, rfl⟩
      obtain ⟨h01, h02, h12⟩ := hi_ne (ir.1.1 : ZMod 3)
      dsimp only [subFourCosetB2]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · simp [h12]
      · simp [h01, h02]
      · simp [(by decide : (0 : ZMod 2) ≠ 1), h01, h02]
  · rcases mem_biUnion.mp h5 with ⟨i, _, hi⟩
    rcases mem_biUnion.mp hi with ⟨F, hF, hmem⟩
    rcases mem_image.mp hmem with ⟨⟨e₁, e₂⟩, hee, rfl⟩
    rw [mem_product] at hee
    have hed := (subFourRemFactors_props s).2.2.1
    obtain ⟨h01, _, _⟩ := hi_ne i
    rw [card_union_of_disjoint]
    · rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        hed F hF e₁ hee.1, hed F hF e₂ hee.2]
    · rw [disjoint_left]
      rintro q hq1 hq2
      rcases mem_image.mp hq1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hq2 with ⟨_, _, heq⟩
      exact h01 (Prod.mk.inj (Sum.inr.inj heq)).2.symm

private lemma twentyFour_mul_card_sqsSubFourProdBlocks_le (s : ℕ)
    {B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))))}
    (hB₀ : IsSteinerQuadruple (2 + 6 * (2 * (s + 1 + 1))) B₀) :
    let m := 2 * (s + 1 + 1)
    24 * #(sqsSubFourProdBlocks s B₀) ≤ (2 + 18 * m) * (2 + 18 * m - 1) * (2 + 18 * m - 2) := by
  dsimp only
  let m := 2 * (s + 1 + 1)
  let W := ZMod m × (ZMod 3 × ZMod 2)
  let Out := Fin 2 ⊕ (W × ZMod 3)
  have hW_card : #(univ : Finset W) = 6 * m := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    ring
  have h24_B₀ : 24 * #B₀ = (2 + 6 * m) * (6 * m + 1) * (6 * m) := by
    have h := hB₀.twentyFour_mul_card_eq
    have hs1 : 2 + 6 * m - 1 = 6 * m + 1 := by omega
    have hs2 : 2 + 6 * m - 2 = 6 * m := by omega
    rwa [hs1, hs2] at h
  have hc1 : #((univ : Finset (ZMod 3)).biUnion fun i ↦
      B₀.image fun β ↦ β.map (subFourLevelEmb s i)) ≤ 3 * #B₀ := by
    refine card_biUnion_le.trans ?_
    calc ∑ i ∈ (univ : Finset (ZMod 3)), #(B₀.image fun β ↦ β.map (subFourLevelEmb s i))
        ≤ ∑ _i ∈ (univ : Finset (ZMod 3)), #B₀ := sum_le_sum fun _ _ ↦ card_image_le
      _ = 3 * #B₀ := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hc2 : #(((univ : Finset (Fin 2)) ×ˢ ((univ : Finset W) ×ˢ (univ : Finset W))).image
      fun uw ↦ ({Sum.inl uw.1, Sum.inr (uw.2.1, 0), Sum.inr (uw.2.2, 1),
        Sum.inr ((-uw.2.1.1 - uw.2.2.1,
          (-uw.2.1.2.1 - uw.2.2.2.1, (uw.1.1 : ZMod 2) - uw.2.1.2.2 - uw.2.2.2.2)), 2)} :
        Finset Out)) ≤ 72 * m ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_univ, Fintype.card_fin, hW_card]
    ring_nf
    exact le_rfl
  have hdom_aa : #(univ : Finset (ZMod m × ZMod m)) = m ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card, sq]
  have hc3a : #((univ : Finset (Fin 72)).biUnion fun idx ↦
      let iq := cqs211At idx
      ((univ : Finset (ZMod m × ZMod m))).image fun aa ↦
        ({Sum.inr ((aa.1, iq.2.1), iq.1), Sum.inr ((aa.1, iq.2.2.1), iq.1),
          Sum.inr ((aa.2, iq.2.2.2.1), iq.1 + 1),
          Sum.inr ((-aa.1 - aa.2, iq.2.2.2.2), iq.1 + 2)} : Finset Out)) ≤ 72 * m ^ 2 := by
    refine card_biUnion_le.trans ?_
    calc ∑ idx ∈ (univ : Finset (Fin 72)), _
        ≤ ∑ _idx ∈ (univ : Finset (Fin 72)), m ^ 2 :=
          sum_le_sum fun _ _ ↦ card_image_le.trans hdom_aa.le
      _ = 72 * m ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hc3b : #((univ : Finset (Fin 99)).biUnion fun idx ↦
      let iq := cqs22At idx
      ((univ : Finset (ZMod m × ZMod m))).image fun aa ↦
        ({Sum.inr ((aa.1, iq.2.1), iq.1), Sum.inr ((aa.1, iq.2.2.1), iq.1),
          Sum.inr ((aa.2, iq.2.2.2.1), iq.1 + 1),
          Sum.inr ((aa.2, iq.2.2.2.2), iq.1 + 1)} : Finset Out)) ≤ 99 * m ^ 2 := by
    refine card_biUnion_le.trans ?_
    calc ∑ idx ∈ (univ : Finset (Fin 99)), _
        ≤ ∑ _idx ∈ (univ : Finset (Fin 99)), m ^ 2 :=
          sum_le_sum fun _ _ ↦ card_image_le.trans hdom_aa.le
      _ = 99 * m ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hc4 : #((univ : Finset (Fin 3 × Fin (2 * (s + 1) + 1))).biUnion fun ir ↦
      ((univ : Finset ((ZMod m × ZMod 3) × W)).image (subFourCosetB1 s ir)) ∪
      ((univ : Finset ((ZMod m × ZMod 3) × W)).image (subFourCosetB2 s ir))) ≤
      108 * (2 * s + 3) * m ^ 2 := by
    refine card_biUnion_le.trans ?_
    have hdom4 : #(univ : Finset ((ZMod m × ZMod 3) × W)) = 18 * m ^ 2 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, ZMod.card, ZMod.card]
      ring
    calc ∑ ir ∈ (univ : Finset (Fin 3 × Fin (2 * (s + 1) + 1))), _
        ≤ ∑ _ir ∈ (univ : Finset (Fin 3 × Fin (2 * (s + 1) + 1))), (18 * m ^ 2 + 18 * m ^ 2) :=
          sum_le_sum fun _ _ ↦ (card_union_le _ _).trans
            (add_le_add (card_image_le.trans hdom4.le) (card_image_le.trans hdom4.le))
      _ = 108 * (2 * s + 3) * m ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]
          ring
  have hc5 : #((univ : Finset (ZMod 3)).biUnion fun i ↦
      (subFourRemFactors s).biUnion fun F ↦
        (F ×ˢ F).image fun ee ↦
          (ee.1.image fun p ↦ (Sum.inr (p, i) : Out)) ∪
            (ee.2.image fun q ↦ Sum.inr (q, i + 1))) ≤
      108 * (2 * s + 3) * m ^ 2 := by
    obtain ⟨hf_cnt, hf_sz, _, _⟩ := subFourRemFactors_props s
    have hm_sub : m - 1 = 2 * s + 3 := by dsimp only [m]; omega
    rw [hm_sub] at hf_cnt
    refine card_biUnion_le.trans ?_
    have hF_sum : ∀ i : ZMod 3,
        #((subFourRemFactors s).biUnion fun F ↦
          (F ×ˢ F).image fun ee ↦
            (ee.1.image fun p ↦ (Sum.inr (p, i) : Out)) ∪
              (ee.2.image fun q ↦ Sum.inr (q, i + 1))) ≤
          36 * (2 * s + 3) * m ^ 2 := by
      intro i
      refine card_biUnion_le.trans ?_
      calc ∑ F ∈ subFourRemFactors s, #((F ×ˢ F).image _)
          ≤ ∑ _F ∈ subFourRemFactors s, (3 * m) * (3 * m) := sum_le_sum fun F hF ↦
            card_image_le.trans
              (by rw [card_product]; exact Nat.mul_le_mul (hf_sz F hF) (hf_sz F hF))
        _ = #(subFourRemFactors s) * (9 * m ^ 2) := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ (4 * (2 * s + 3)) * (9 * m ^ 2) := Nat.mul_le_mul_right _ hf_cnt
        _ = 36 * (2 * s + 3) * m ^ 2 := by ring
    calc ∑ i ∈ (univ : Finset (ZMod 3)), _
        ≤ ∑ _i ∈ (univ : Finset (ZMod 3)), 36 * (2 * s + 3) * m ^ 2 :=
          sum_le_sum fun i _ ↦ hF_sum i
      _ = 108 * (2 * s + 3) * m ^ 2 := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]; ring
  have htot : #(sqsSubFourProdBlocks s B₀) ≤
      3 * #B₀ + (72 * m ^ 2 + 72 * m ^ 2 + 99 * m ^ 2 +
        108 * (2 * s + 3) * m ^ 2 + 108 * (2 * s + 3) * m ^ 2) := by
    dsimp only [sqsSubFourProdBlocks]
    refine (card_union_le _ _).trans ?_
    rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
    refine add_le_add ?_ hc5
    refine (card_union_le _ _).trans (add_le_add ?_ hc4)
    refine (card_union_le _ _).trans (add_le_add ?_ hc3b)
    refine (card_union_le _ _).trans (add_le_add ?_ hc3a)
    exact (card_union_le _ _).trans (add_le_add hc1 hc2)
  have h24_tot := Nat.mul_le_mul_left 24 htot
  have hs1 : 2 + 18 * m - 1 = 18 * m + 1 := by omega
  have hs2 : 2 + 18 * m - 2 = 18 * m := by omega
  rw [hs1, hs2]
  have hpoly : 3 * ((2 + 6 * m) * (6 * m + 1) * (6 * m)) +
      24 * (72 * m ^ 2 + 72 * m ^ 2 + 99 * m ^ 2 +
        108 * (2 * s + 3) * m ^ 2 + 108 * (2 * s + 3) * m ^ 2) =
      (2 + 18 * m) * (18 * m + 1) * (18 * m) := by
    dsimp only [m]
    ring
  calc 24 * #(sqsSubFourProdBlocks s B₀)
      ≤ 24 * (3 * #B₀) + 24 * (72 * m ^ 2 + 72 * m ^ 2 + 99 * m ^ 2 +
          108 * (2 * s + 3) * m ^ 2 + 108 * (2 * s + 3) * m ^ 2) := by
        simpa [mul_add] using h24_tot
    _ = 3 * (24 * #B₀) + 24 * (72 * m ^ 2 + 72 * m ^ 2 + 99 * m ^ 2 +
          108 * (2 * s + 3) * m ^ 2 + 108 * (2 * s + 3) * m ^ 2) := by ring
    _ = (2 + 18 * m) * (18 * m + 1) * (18 * m) := by rw [h24_B₀, hpoly]

/-! ### Part 4: Triple-Coverage Lemmas for `sqsSubFourProdBlocks` -/

private lemma fam2_mem_sqsSubFourProdBlocks {s : ℕ}
    {B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))))}
    (u : Fin 2) (w₀ w₁ : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) :
    ({Sum.inl u, Sum.inr (w₀, 0), Sum.inr (w₁, 1),
      Sum.inr ((-w₀.1 - w₁.1,
        (-w₀.2.1 - w₁.2.1, (u.1 : ZMod 2) - w₀.2.2 - w₁.2.2)), 2)} :
      Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3))) ∈
      sqsSubFourProdBlocks s B₀ := by
  dsimp only [sqsSubFourProdBlocks]
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image.mpr
      ⟨(u, w₀, w₁), mem_product.mpr ⟨mem_univ u, mem_product.mpr ⟨mem_univ w₀, mem_univ w₁⟩⟩,
        rfl⟩)))))

private lemma subFour_u_two_levels_cover {s : ℕ}
    (B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)))))
    (u : Fin 2) (p q : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))
    {l₁ l₂ : ZMod 3} (hne : l₁ ≠ l₂) :
    ∃ γ ∈ sqsSubFourProdBlocks s B₀,
      Sum.inl u ∈ γ ∧ Sum.inr (p, l₁) ∈ γ ∧ Sum.inr (q, l₂) ∈ γ := by
  let third : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2) →
      ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2) →
      ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2) := fun w₀ w₁ ↦
    (-w₀.1 - w₁.1, (-w₀.2.1 - w₁.2.1, (u.1 : ZMod 2) - w₀.2.2 - w₁.2.2))
  have hthird_inv : ∀ w₀ w₁, third w₀ (third w₀ w₁) = w₁ ∧ third (third w₁ w₀) w₁ = w₀ := by
    intro ⟨a₀, y₀, e₀⟩ ⟨a₁, y₁, e₁⟩
    dsimp only [third]
    constructor <;> (ext <;> dsimp only <;> ring)
  rcases zmod3_dich l₁ with rfl | rfl | rfl <;> rcases zmod3_dich l₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨_, fam2_mem_sqsSubFourProdBlocks u p q, by simp, by simp, by simp⟩
  · refine ⟨_, fam2_mem_sqsSubFourProdBlocks u p (third p q), by simp, by simp, ?_⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_singleton.mpr (congrArg (fun x ↦ Sum.inr (x, (2 : ZMod 3))) (hthird_inv p q).1.symm))))
  · exact ⟨_, fam2_mem_sqsSubFourProdBlocks u q p, by simp, by simp, by simp⟩
  · exact absurd rfl hne
  · refine ⟨_, fam2_mem_sqsSubFourProdBlocks u (third p q) p, by simp, by simp, ?_⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_singleton.mpr (congrArg (fun x ↦ Sum.inr (x, (2 : ZMod 3))) (hthird_inv q p).2.symm))))
  · refine ⟨_, fam2_mem_sqsSubFourProdBlocks u q (third q p), by simp, ?_, by simp⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_singleton.mpr (congrArg (fun x ↦ Sum.inr (x, (2 : ZMod 3))) (hthird_inv q p).1.symm))))
  · refine ⟨_, fam2_mem_sqsSubFourProdBlocks u (third q p) q, by simp, ?_, by simp⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_singleton.mpr (congrArg (fun x ↦ Sum.inr (x, (2 : ZMod 3))) (hthird_inv p q).2.symm))))
  · exact absurd rfl hne

private lemma subFour_same_a_two_one_cover {s : ℕ}
    (B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)))))
    (a a' : ZMod (2 * (s + 1 + 1))) {l l' : ZMod 3} (hll' : l' ≠ l)
    {p₀ p₁ : ZMod 3 × ZMod 2} (hp : p₀ ≠ p₁) (r : ZMod 3 × ZMod 2) :
    ∃ γ ∈ sqsSubFourProdBlocks s B₀,
      Sum.inr ((a, p₀), l) ∈ γ ∧ Sum.inr ((a, p₁), l) ∈ γ ∧ Sum.inr ((a', r), l') ∈ γ := by
  have hi_ne : ∀ i : ZMod 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  rcases exists_cqs_two_one_cover hll' hp r with ⟨iq, hiq, h0, h1, h2⟩ | ⟨iq, hiq, h0, h1, h2⟩
  · obtain ⟨hn01, hn02, hn12⟩ := hi_ne iq.1
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h0 h1 h2
    have hl_eq : l = iq.1 := by
      rcases h0 with ⟨hl, hp0⟩ | ⟨hl, hp0⟩ | ⟨hl, hp0⟩ | ⟨hl, hp0⟩
      · exact hl
      · exact hl
      · rcases h1 with ⟨hl1, _⟩ | ⟨hl1, _⟩ | ⟨_, hp1⟩ | ⟨hl1, _⟩
        exacts [hl1, hl1, absurd (hp0.trans hp1.symm) hp, absurd (hl.symm.trans hl1) hn12]
      · rcases h1 with ⟨hl1, _⟩ | ⟨hl1, _⟩ | ⟨hl1, _⟩ | ⟨_, hp1⟩
        exacts [hl1, hl1, absurd (hl1.symm.trans hl) hn12, absurd (hp0.trans hp1.symm) hp]
    subst hl_eq
    have hp0_mem : p₀ = iq.2.1 ∨ p₀ = iq.2.2.1 := by
      rcases h0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
      exacts [Or.inl h, Or.inr h, absurd hl hn01, absurd hl hn02]
    have hp1_mem : p₁ = iq.2.1 ∨ p₁ = iq.2.2.1 := by
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
      exacts [Or.inl h, Or.inr h, absurd hl hn01, absurd hl hn02]
    have hr_mem : (l' = iq.1 + 1 ∧ r = iq.2.2.2.1) ∨ (l' = iq.1 + 2 ∧ r = iq.2.2.2.2) := by
      rcases h2 with ⟨hl, _⟩ | ⟨hl, _⟩ | h1' | h2'
      exacts [absurd hl hll', absurd hl hll', Or.inl h1', Or.inr h2']
    obtain ⟨idx, hidx⟩ := exists_cqs211At hiq
    rcases hr_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨{Sum.inr ((a, iq.2.1), iq.1), Sum.inr ((a, iq.2.2.1), iq.1),
          Sum.inr ((a', iq.2.2.2.1), iq.1 + 1), Sum.inr ((-a - a', iq.2.2.2.2), iq.1 + 2)},
        ?_, ?_, ?_, by simp⟩
      · dsimp only [sqsSubFourProdBlocks]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨idx, mem_univ idx,
            mem_image.mpr ⟨(a, a'), mem_univ _, by simp only [hidx]⟩⟩))))
      · rcases hp0_mem with rfl | rfl <;> simp
      · rcases hp1_mem with rfl | rfl <;> simp
    · refine ⟨{Sum.inr ((a, iq.2.1), iq.1), Sum.inr ((a, iq.2.2.1), iq.1),
          Sum.inr ((-a - a', iq.2.2.2.1), iq.1 + 1),
          Sum.inr ((-a - (-a - a'), iq.2.2.2.2), iq.1 + 2)}, ?_, ?_, ?_, ?_⟩
      · dsimp only [sqsSubFourProdBlocks]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨idx, mem_univ idx,
            mem_image.mpr ⟨(a, -a - a'), mem_univ _, by simp only [hidx]⟩⟩))))
      · rcases hp0_mem with rfl | rfl <;> simp
      · rcases hp1_mem with rfl | rfl <;> simp
      · have ha : -a - (-a - a') = a' := by ring
        simp [ha]
  · obtain ⟨idx, hidx⟩ := exists_cqs22At hiq
    obtain ⟨hn01, _, _⟩ := hi_ne iq.1
    let a_i := if l == iq.1 then a else a'
    let a_ip1 := if l == iq.1 then a' else a
    let γ₀ : Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3)) :=
      {Sum.inr ((a_i, iq.2.1), iq.1), Sum.inr ((a_i, iq.2.2.1), iq.1),
       Sum.inr ((a_ip1, iq.2.2.2.1), iq.1 + 1), Sum.inr ((a_ip1, iq.2.2.2.2), iq.1 + 1)}
    have hγ₀ : γ₀ ∈ sqsSubFourProdBlocks s B₀ :=
      mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨idx, mem_univ idx,
          mem_image.mpr ⟨(a_i, a_ip1), mem_univ _, by simp only [γ₀, hidx]⟩⟩)))
    have hmem_i : ∀ q, (l, q) ∈ ({(iq.1, iq.2.1), (iq.1, iq.2.2.1),
        (iq.1 + 1, iq.2.2.2.1), (iq.1 + 1, iq.2.2.2.2)} : Finset _) →
        Sum.inr ((a, q), l) ∈ γ₀ := by
      intro q hq
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [γ₀, a_i]
      · simp [γ₀, a_i]
      · simp [γ₀, a_ip1, beq_iff_eq, hn01.symm]
      · simp [γ₀, a_ip1, beq_iff_eq, hn01.symm]
    have hmem_l' : (l', r) ∈ ({(iq.1, iq.2.1), (iq.1, iq.2.2.1),
        (iq.1 + 1, iq.2.2.2.1), (iq.1 + 1, iq.2.2.2.2)} : Finset _) →
        Sum.inr ((a', r), l') ∈ γ₀ := by
      have hl_dich : l = iq.1 ∨ l = iq.1 + 1 := by
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h0
        rcases h0 with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ <;> [left; left; right; right] <;>
          exact hl
      intro hr
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [γ₀, a_i, beq_iff_eq, hll'.symm]
      · simp [γ₀, a_i, beq_iff_eq, hll'.symm]
      · rcases hl_dich with rfl | hli
        · simp [γ₀, a_ip1]
        · exact absurd hli.symm hll'
      · rcases hl_dich with rfl | hli
        · simp [γ₀, a_ip1]
        · exact absurd hli.symm hll'
    exact ⟨γ₀, hγ₀, hmem_i p₀ h0, hmem_i p₁ h1, hmem_l' h2⟩

private lemma subFour_diff_a_two_one_cover {s : ℕ}
    (B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)))))
    {l l' : ZMod 3} (hll' : l' ≠ l)
    {w₀ w₁ : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)} (ha_ne : w₀.1 ≠ w₁.1)
    (w' : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) :
    ∃ γ ∈ sqsSubFourProdBlocks s B₀,
      Sum.inr (w₀, l) ∈ γ ∧ Sum.inr (w₁, l) ∈ γ ∧ Sum.inr (w', l') ∈ γ := by
  let n := s + 1
  let m := 2 * (s + 1 + 1)
  have hl_dich : l' = l + 1 ∨ l' = l + 2 := by
    have h : ∀ a b : ZMod 3, b ≠ a → b = a + 1 ∨ b = a + 2 := by decide
    exact h l l' hll'
  have apply_remFactor :
      ∀ (x y : ZMod m × (ZMod 3 × ZMod 2))
        (F : Finset (Finset (ZMod m × (ZMod 3 × ZMod 2)))),
        F ∈ subFourRemFactors s → ({x, y} : Finset _) ∈ F →
        ∃ γ ∈ sqsSubFourProdBlocks s B₀,
          Sum.inr (x, l) ∈ γ ∧ Sum.inr (y, l) ∈ γ ∧ Sum.inr (w', l') ∈ γ := by
    intro x y F hF hwF
    obtain ⟨e₂, he₂F, hw'⟩ := (subFourRemFactors_props s).2.2.2 F hF w'
    rcases hl_dich with rfl | rfl
    · refine ⟨(({x, y} : Finset _).image fun p ↦ Sum.inr (p, l)) ∪
          (e₂.image fun q ↦ Sum.inr (q, l + 1)), ?_,
        mem_union_left _ (mem_image.mpr ⟨x, by simp, rfl⟩),
        mem_union_left _ (mem_image.mpr ⟨y, by simp, rfl⟩),
        mem_union_right _ (mem_image.mpr ⟨w', hw', rfl⟩)⟩
      dsimp only [sqsSubFourProdBlocks]
      exact mem_union_right _ (mem_biUnion.mpr ⟨l, mem_univ l,
        mem_biUnion.mpr ⟨F, hF, mem_image.mpr ⟨({x, y}, e₂), mem_product.mpr ⟨hwF, he₂F⟩, rfl⟩⟩⟩)
    · have hl2 : (l + 2) + 1 = l := by
        have h3 : (2 + 1 : ZMod 3) = 0 := by decide
        rw [add_assoc, h3, add_zero]
      refine ⟨(e₂.image fun p ↦ Sum.inr (p, l + 2)) ∪
          (({x, y} : Finset _).image fun q ↦ Sum.inr (q, (l + 2) + 1)), ?_,
        mem_union_right _ (mem_image.mpr ⟨x, by simp, congrArg (fun k ↦ Sum.inr (x, k)) hl2⟩),
        mem_union_right _ (mem_image.mpr ⟨y, by simp, congrArg (fun k ↦ Sum.inr (y, k)) hl2⟩),
        mem_union_left _ (mem_image.mpr ⟨w', hw', rfl⟩)⟩
      dsimp only [sqsSubFourProdBlocks]
      exact mem_union_right _ (mem_biUnion.mpr ⟨l + 2, mem_univ _,
        mem_biUnion.mpr ⟨F, hF, mem_image.mpr ⟨(e₂, {x, y}), mem_product.mpr ⟨he₂F, hwF⟩, rfl⟩⟩⟩)
  rcases w₀ with ⟨a₀, y₀, e₀⟩
  rcases w₁ with ⟨a₁, y₁, e₁⟩
  dsimp only at ha_ne
  -- Helper for bipartite pair `{(a_z, (y_z, 0)), (a_o, (y_o, 1))}` with `a_z ≠ a_o`:
  have bip_case : ∀ (a_z a_o : ZMod m) (y_z y_o : ZMod 3), a_z ≠ a_o →
      ∃ γ ∈ sqsSubFourProdBlocks s B₀,
        Sum.inr ((a_z, (y_z, 0)), l) ∈ γ ∧ Sum.inr ((a_o, (y_o, 1)), l) ∈ γ ∧
          Sum.inr (w', l') ∈ γ := by
    intro a_z a_o y_z y_o hazo
    let sh : ZMod m × ZMod 3 := (a_o - a_z, y_o - y_z)
    by_cases hused : sh ∈ subFourUsedShifts s
    · rcases mem_image.mp hused with ⟨⟨r₀, sgn⟩, _, hsh⟩
      let l_fin : Fin 3 := ⟨l.val, l.val_lt⟩
      have hl_eq : (l_fin.1 : ZMod 3) = l := ZMod.natCast_zmod_val l
      let ir : Fin 3 × Fin (2 * (s + 1) + 1) := (l_fin, r₀)
      let d := miraclePairNat s r₀
      let sa : ZMod m := (d.sa : ZMod m)
      let c1a : ZMod m := if d.posSgn then (d.ca : ZMod m) else -(d.ca : ZMod m)
      let c1y : ZMod 3 := if d.posSgn then (d.cy : ZMod 3) else -(d.cy : ZMod 3)
      have hsh_dich : (sh.1 = c1a ∧ sh.2 = c1y) ∨ (sh.1 = -c1a ∧ sh.2 = -c1y) := by
        have h1 := (congrArg Prod.fst hsh).symm
        have h2 := (congrArg Prod.snd hsh).symm
        dsimp only [miracleSignedShift] at h1 h2
        dsimp only [c1a, c1y, d]
        cases sgn <;> cases (miraclePairNat s r₀).posSgn <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨by rw [h1], by rw [h2]⟩,
          Or.inr ⟨by rw [h1, neg_neg], by rw [h2, neg_neg]⟩, Or.inl ⟨h1, h2⟩]
      have mem_b1 : ∀ ayw, subFourCosetB1 s ir ayw ∈ sqsSubFourProdBlocks s B₀ := fun ayw ↦
        mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨ir, mem_univ ir, mem_union_left _ (mem_image.mpr ⟨ayw, mem_univ _, rfl⟩)⟩))
      have mem_b2 : ∀ ayw, subFourCosetB2 s ir ayw ∈ sqsSubFourProdBlocks s B₀ := fun ayw ↦
        mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨ir, mem_univ ir, mem_union_right _ (mem_image.mpr ⟨ayw, mem_univ _, rfl⟩)⟩))
      rcases w' with ⟨a', y', e'⟩
      rcases hsh_dich with ⟨hca, hcy⟩ | ⟨hca, hcy⟩
      · have hao : a_z + c1a = a_o := by rw [← hca]; dsimp only [sh]; ring
        have hyo : y_z + c1y = y_o := by rw [← hcy]; dsimp only [sh]; ring
        rcases hl_dich with rfl | rfl
        · let ayw := ((a_z, y_z), (a', (y', e')))
          refine ⟨subFourCosetB1 s ir ayw, mem_b1 ayw,
            by rw [← hl_eq]; exact mem_insert_self _ _,
            by rw [← hao, ← hyo, ← hl_eq]; exact mem_insert_of_mem (mem_insert_self _ _),
            by rw [← hl_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))⟩
        · let ayw := ((a_z, y_z), (sa - a_z - a', (l - y_z - y', -e')))
          refine ⟨subFourCosetB1 s ir ayw, mem_b1 ayw,
            by rw [← hl_eq]; exact mem_insert_self _ _,
            by rw [← hao, ← hyo, ← hl_eq]; exact mem_insert_of_mem (mem_insert_self _ _), ?_⟩
          have h4 : ((a', (y', e')), l + 2) = ((sa - a_z - (sa - a_z - a'),
              ((l_fin.1 : ZMod 3) - y_z - (l - y_z - y'), - -e')), (l_fin.1 : ZMod 3) + 2) :=
            Prod.ext (Prod.ext (by ring) (Prod.ext (by rw [hl_eq]; ring) (neg_neg e').symm))
              (congrArg (· + 2) hl_eq.symm)
          rw [h4]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · have hao : a_z - c1a = a_o := by rw [sub_eq_add_neg, ← hca]; dsimp only [sh]; ring
        have hyo : y_z - c1y = y_o := by rw [sub_eq_add_neg, ← hcy]; dsimp only [sh]; ring
        rcases hl_dich with rfl | rfl
        · let ayw := ((a_z, y_z), (a', (y', e')))
          refine ⟨subFourCosetB2 s ir ayw, mem_b2 ayw,
            by rw [← hl_eq]; exact mem_insert_self _ _,
            by rw [← hao, ← hyo, ← hl_eq]; exact mem_insert_of_mem (mem_insert_self _ _),
            by rw [← hl_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))⟩
        · let ayw := ((a_z, y_z), (sa - (a_z - c1a) - a', (l - (y_z - c1y) - y', 1 - e')))
          refine ⟨subFourCosetB2 s ir ayw, mem_b2 ayw,
            by rw [← hl_eq]; exact mem_insert_self _ _,
            by rw [← hao, ← hyo, ← hl_eq]; exact mem_insert_of_mem (mem_insert_self _ _), ?_⟩
          have h4 : ((a', (y', e')), l + 2) = ((sa - (a_z - c1a) - (sa - (a_z - c1a) - a'),
              ((l_fin.1 : ZMod 3) - (y_z - c1y) - (l - (y_z - c1y) - y'), 1 - (1 - e'))),
              (l_fin.1 : ZMod 3) + 2) :=
            Prod.ext (Prod.ext (by ring) (Prod.ext (by rw [hl_eq]; ring) (by ring)))
              (congrArg (· + 2) hl_eq.symm)
          rw [h4]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · have hne0 : sh.1 ≠ 0 := sub_ne_zero.mpr hazo.symm
      have hF_mem : subFourBipFactor s sh ∈ subFourRemFactors s := by
        dsimp only [subFourRemFactors]
        exact mem_union_right _ (mem_image.mpr ⟨sh,
          mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hne0, mem_univ _⟩, mem_univ _⟩, hused⟩,
          rfl⟩)
      have hedge : ({(a_z, (y_z, (0 : ZMod 2))), (a_o, (y_o, 1))} : Finset _) ∈
          subFourBipFactor s sh := by
        dsimp only [subFourBipFactor]
        refine mem_image.mpr ⟨(a_z, y_z), mem_univ _, ?_⟩
        have ha : a_z + sh.1 = a_o := by dsimp only [sh]; ring
        have hy : y_z + sh.2 = y_o := by dsimp only [sh]; ring
        rw [ha, hy]
      exact apply_remFactor _ _ _ hF_mem hedge
  by_cases he01 : e₀ = e₁
  · subst he01
    obtain ⟨r, hxy | hyx⟩ := exists_orientedEvenPairs_of_ne ha_ne
    · refine apply_remFactor _ _ (subFourSameFactor n r (y₁ - y₀))
        (mem_union_left _ (mem_image.mpr ⟨(r, y₁ - y₀), mem_univ _, rfl⟩)) ?_
      refine mem_image.mpr ⟨((a₀, a₁), (y₀, e₀)), mem_product.mpr ⟨hxy, mem_univ _⟩, ?_⟩
      have hy : y₀ + (y₁ - y₀) = y₁ := by ring
      rw [hy]
    · refine apply_remFactor _ _ (subFourSameFactor n r (y₀ - y₁))
        (mem_union_left _ (mem_image.mpr ⟨(r, y₀ - y₁), mem_univ _, rfl⟩)) ?_
      refine mem_image.mpr ⟨((a₁, a₀), (y₁, e₀)), mem_product.mpr ⟨hyx, mem_univ _⟩, ?_⟩
      have hy : y₁ + (y₀ - y₁) = y₀ := by ring
      rw [hy, pair_comm]
  · rcases zmod2_dich e₀ with rfl | rfl <;> rcases zmod2_dich e₁ with rfl | rfl
    · exact absurd rfl he01
    · exact bip_case a₀ a₁ y₀ y₁ ha_ne
    · obtain ⟨γ, hγ, h1, h0, h'⟩ := bip_case a₁ a₀ y₁ y₀ ha_ne.symm
      exact ⟨γ, hγ, h0, h1, h'⟩
    · exact absurd rfl he01

private lemma subFour_transversal_zero_a_cover {s : ℕ}
    (B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)))))
    {w₀ w₁ w₂ : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)}
    (ha_zero : w₀.1 + w₁.1 + w₂.1 = 0) :
    ∃ γ ∈ sqsSubFourProdBlocks s B₀,
      Sum.inr (w₀, 0) ∈ γ ∧ Sum.inr (w₁, 1) ∈ γ ∧ Sum.inr (w₂, 2) ∈ γ := by
  by_cases hy0 : w₀.2.1 + w₁.2.1 + w₂.2.1 = 0
  · let e_sum := w₀.2.2 + w₁.2.2 + w₂.2.2
    let u : Fin 2 := if e_sum = 0 then 0 else 1
    have hu_eq : (u.1 : ZMod 2) = e_sum := by
      dsimp only [u]
      rcases zmod2_dich e_sum with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    refine ⟨_, fam2_mem_sqsSubFourProdBlocks u w₀ w₁, by simp, by simp, ?_⟩
    have ha2 : -w₀.1 - w₁.1 = w₂.1 := by
      calc -w₀.1 - w₁.1 = -(w₀.1 + w₁.1 + w₂.1) + w₂.1 := by ring
        _ = w₂.1 := by rw [ha_zero, neg_zero, zero_add]
    have hy2 : -w₀.2.1 - w₁.2.1 = w₂.2.1 := by
      calc -w₀.2.1 - w₁.2.1 = -(w₀.2.1 + w₁.2.1 + w₂.2.1) + w₂.2.1 := by ring
        _ = w₂.2.1 := by rw [hy0, neg_zero, zero_add]
    have he2 : (u.1 : ZMod 2) - w₀.2.2 - w₁.2.2 = w₂.2.2 := by rw [hu_eq]; dsimp only [e_sum]; ring
    rcases w₂ with ⟨a₂, y₂, e₂⟩
    have hw2 : (-w₀.1 - w₁.1, (-w₀.2.1 - w₁.2.1, (u.1 : ZMod 2) - w₀.2.2 - w₁.2.2)) =
        (a₂, (y₂, e₂)) := Prod.ext ha2 (Prod.ext hy2 he2)
    rw [← hw2]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  · obtain ⟨iq, hiq, h0, h1, h2⟩ := exists_cqs_transversal_cover hy0
    obtain ⟨idx, hidx⟩ := exists_cqs211At hiq
    let a_of : ZMod 3 → ZMod (2 * (s + 1 + 1)) := fun l ↦
      if l == 0 then w₀.1 else if l == 1 then w₁.1 else w₂.1
    have ha_cyc : a_of iq.1 + a_of (iq.1 + 1) + a_of (iq.1 + 2) = 0 := by
      rcases zmod3_dich iq.1 with hi0 | hi1 | hi2
      · rw [hi0]; exact ha_zero
      · rw [hi1]; change w₁.1 + w₂.1 + w₀.1 = 0
        exact (by ring : w₁.1 + w₂.1 + w₀.1 = w₀.1 + w₁.1 + w₂.1).trans ha_zero
      · rw [hi2]; change w₂.1 + w₀.1 + w₁.1 = 0
        exact (by ring : w₂.1 + w₀.1 + w₁.1 = w₀.1 + w₁.1 + w₂.1).trans ha_zero
    have ha_third : -a_of iq.1 - a_of (iq.1 + 1) = a_of (iq.1 + 2) := by
      calc -a_of iq.1 - a_of (iq.1 + 1)
          = -(a_of iq.1 + a_of (iq.1 + 1) + a_of (iq.1 + 2)) + a_of (iq.1 + 2) := by ring
        _ = a_of (iq.1 + 2) := by rw [ha_cyc, neg_zero, zero_add]
    let γ₀ : Finset (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3)) :=
      {Sum.inr ((a_of iq.1, iq.2.1), iq.1), Sum.inr ((a_of iq.1, iq.2.2.1), iq.1),
       Sum.inr ((a_of (iq.1 + 1), iq.2.2.2.1), iq.1 + 1),
       Sum.inr ((-a_of iq.1 - a_of (iq.1 + 1), iq.2.2.2.2), iq.1 + 2)}
    have hγ₀_mem : γ₀ ∈ sqsSubFourProdBlocks s B₀ :=
      mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨idx, mem_univ idx,
          mem_image.mpr ⟨(a_of iq.1, a_of (iq.1 + 1)), mem_univ _, by simp only [γ₀, hidx]⟩⟩))))
    have lift_pt : ∀ (l : ZMod 3) (p : ZMod 3 × ZMod 2),
        (l, p) ∈ ({(iq.1, iq.2.1), (iq.1, iq.2.2.1), (iq.1 + 1, iq.2.2.2.1),
          (iq.1 + 2, iq.2.2.2.2)} : Finset _) →
        Sum.inr ((a_of l, p), l) ∈ γ₀ := by
      intro l p hmem
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [by simp [γ₀], by simp [γ₀], by simp [γ₀], by simp [γ₀, ha_third]]
    exact ⟨γ₀, hγ₀_mem, lift_pt 0 w₀.2 h0, lift_pt 1 w₁.2 h1, lift_pt 2 w₂.2 h2⟩

private lemma subFour_zmod2_third {a b c s : ZMod 2} (hsum : a + b + c = s) :
    (s = 0 → a = 0 → c = -b) ∧ (s = 0 → a = 1 → c = 1 - b) ∧
      (s = 1 → a = 0 → c = 1 - b) ∧ (s = 1 → a = 1 → c = -b) := by
  revert a b c s
  decide

private lemma subFour_transversal_nonzero_a_cover {s : ℕ}
    (B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)))))
    {w₀ w₁ w₂ : ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)}
    (ha_ne : w₀.1 + w₁.1 + w₂.1 ≠ 0) :
    ∃ γ ∈ sqsSubFourProdBlocks s B₀,
      Sum.inr (w₀, 0) ∈ γ ∧ Sum.inr (w₁, 1) ∈ γ ∧ Sum.inr (w₂, 2) ∈ γ := by
  let m := 2 * (s + 1 + 1)
  let pt : ZMod 3 → ZMod m × (ZMod 3 × ZMod 2) := fun l ↦
    if l == 0 then w₀ else if l == 1 then w₁ else w₂
  let asum := w₀.1 + w₁.1 + w₂.1
  let ysum := w₀.2.1 + w₁.2.1 + w₂.2.1
  let esum := w₀.2.2 + w₁.2.2 + w₂.2.2
  have hasum_pos : 1 ≤ asum.val := Nat.pos_of_ne_zero fun hv ↦ ha_ne ((ZMod.val_eq_zero asum).mp hv)
  have hasum_le : asum.val ≤ 2 * (s + 1) + 1 := by have := asum.val_lt; omega
  have hcyc_sum : ∀ i : ZMod 3,
      (pt i).1 + (pt (i + 1)).1 + (pt (i + 2)).1 = asum ∧
        (pt i).2.1 + (pt (i + 1)).2.1 + (pt (i + 2)).2.1 = ysum ∧
        (pt i).2.2 + (pt (i + 1)).2.2 + (pt (i + 2)).2.2 = esum := fun i ↦ by
    rcases zmod3_dich i with rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨by change w₁.1 + w₂.1 + w₀.1 = w₀.1 + w₁.1 + w₂.1; ring,
        by change w₁.2.1 + w₂.2.1 + w₀.2.1 = w₀.2.1 + w₁.2.1 + w₂.2.1; ring,
        by change w₁.2.2 + w₂.2.2 + w₀.2.2 = w₀.2.2 + w₁.2.2 + w₂.2.2; ring⟩
    · exact ⟨by change w₂.1 + w₀.1 + w₁.1 = w₀.1 + w₁.1 + w₂.1; ring,
        by change w₂.2.1 + w₀.2.1 + w₁.2.1 = w₀.2.1 + w₁.2.1 + w₂.2.1; ring,
        by change w₂.2.2 + w₀.2.2 + w₁.2.2 = w₀.2.2 + w₁.2.2 + w₂.2.2; ring⟩
  have hmem_all : ∀ {γ : Finset (Fin 2 ⊕ ((ZMod m × (ZMod 3 × ZMod 2)) × ZMod 3))} (i : ZMod 3),
      Sum.inr (pt i, i) ∈ γ → Sum.inr (pt (i + 1), i + 1) ∈ γ →
      Sum.inr (pt (i + 2), i + 2) ∈ γ →
      Sum.inr (w₀, 0) ∈ γ ∧ Sum.inr (w₁, 1) ∈ γ ∧ Sum.inr (w₂, 2) ∈ γ := fun i h0 h1 h2 ↦ by
    rcases zmod3_dich i with rfl | rfl | rfl
    · exact ⟨h0, h1, h2⟩
    · rw [(by decide : (1 + 2 : ZMod 3) = 0)] at h2; rw [(by decide : (1 + 1 : ZMod 3) = 2)] at h1
      exact ⟨h2, h0, h1⟩
    · rw [(by decide : (2 + 1 : ZMod 3) = 0)] at h1; rw [(by decide : (2 + 2 : ZMod 3) = 1)] at h2
      exact ⟨h1, h2, h0⟩
  have mem_b1 : ∀ ir ayw, subFourCosetB1 s ir ayw ∈ sqsSubFourProdBlocks s B₀ := fun ir ayw ↦
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨ir, mem_univ ir, mem_union_left _ (mem_image.mpr ⟨ayw, mem_univ _, rfl⟩)⟩))
  have mem_b2 : ∀ ir ayw, subFourCosetB2 s ir ayw ∈ sqsSubFourProdBlocks s B₀ := fun ir ayw ↦
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨ir, mem_univ ir, mem_union_right _ (mem_image.mpr ⟨ayw, mem_univ _, rfl⟩)⟩))
  rcases zmod2_dich esum with he0 | he1
  · obtain ⟨r₀, hsa⟩ := exists_miraclePairNat_sa s hasum_pos hasum_le
    let i_fin : Fin 3 := ⟨ysum.val, ysum.val_lt⟩
    let i : ZMod 3 := (i_fin.1 : ZMod 3)
    have hi_eq : i = ysum := ZMod.natCast_zmod_val ysum
    let ir : Fin 3 × Fin (2 * (s + 1) + 1) := (i_fin, r₀)
    let d := miraclePairNat s r₀
    have hsa_cast : (d.sa : ZMod m) = asum := by dsimp only [d]; rw [hsa, ZMod.natCast_zmod_val]
    let c1a : ZMod m := if d.posSgn then (d.ca : ZMod m) else -(d.ca : ZMod m)
    let c1y : ZMod 3 := if d.posSgn then (d.cy : ZMod 3) else -(d.cy : ZMod 3)
    obtain ⟨hsa_sum, hsy_sum, hse_sum⟩ := hcyc_sum i
    rw [← hsa_cast] at hsa_sum; rw [← hi_eq] at hsy_sum
    have hx2 : (pt (i + 2)).1 = (d.sa : ZMod m) - (pt i).1 - (pt (i + 1)).1 := by
      calc (pt (i + 2)).1
          = ((pt i).1 + (pt (i + 1)).1 + (pt (i + 2)).1) - (pt i).1 - (pt (i + 1)).1 := by ring
        _ = (d.sa : ZMod m) - (pt i).1 - (pt (i + 1)).1 := by rw [hsa_sum]
    have hy2 : (pt (i + 2)).2.1 = i - (pt i).2.1 - (pt (i + 1)).2.1 := by
      calc (pt (i + 2)).2.1
          = ((pt i).2.1 + (pt (i + 1)).2.1 + (pt (i + 2)).2.1) - (pt i).2.1 -
              (pt (i + 1)).2.1 := by ring
        _ = i - (pt i).2.1 - (pt (i + 1)).2.1 := by rw [hsy_sum]
    rcases zmod2_dich (pt i).2.2 with hfi0 | hfi1
    · let ayw := (((pt i).1, (pt i).2.1), pt (i + 1))
      refine ⟨subFourCosetB1 s ir ayw, mem_b1 ir ayw,
        hmem_all i ?_ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ?_⟩
      · have hpti : pt i = ((pt i).1, ((pt i).2.1, (0 : ZMod 2))) :=
          Prod.ext rfl (Prod.ext rfl hfi0)
        rw [hpti]; exact mem_insert_self _ _
      · have hpt2 : pt (i + 2) = ((d.sa : ZMod m) - (pt i).1 - (pt (i + 1)).1,
            (i - (pt i).2.1 - (pt (i + 1)).2.1, -(pt (i + 1)).2.2)) :=
          Prod.ext hx2 (Prod.ext hy2 ((subFour_zmod2_third hse_sum).1 he0 hfi0))
        rw [hpt2]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · let ayw := (((pt i).1 + c1a, (pt i).2.1 + c1y), pt (i + 1))
      refine ⟨subFourCosetB2 s ir ayw, mem_b2 ir ayw,
        hmem_all i ?_ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ?_⟩
      · have hpti : pt i = ((pt i).1 + c1a - c1a, ((pt i).2.1 + c1y - c1y, (1 : ZMod 2))) :=
          Prod.ext (add_sub_cancel_right _ _).symm
            (Prod.ext (add_sub_cancel_right _ _).symm hfi1)
        rw [hpti]; exact mem_insert_of_mem (mem_insert_self _ _)
      · have hpt2 : pt (i + 2) = ((d.sa : ZMod m) - ((pt i).1 + c1a - c1a) - (pt (i + 1)).1,
            (i - ((pt i).2.1 + c1y - c1y) - (pt (i + 1)).2.1, 1 - (pt (i + 1)).2.2)) :=
          Prod.ext (by dsimp only; rw [add_sub_cancel_right]; exact hx2)
            (Prod.ext (by dsimp only; rw [add_sub_cancel_right]; exact hy2)
              ((subFour_zmod2_third hse_sum).2.1 he0 hfi1))
        rw [hpt2]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  · obtain ⟨r₀, hta⟩ := exists_miraclePairNat_ta s hasum_pos hasum_le
    let d := miraclePairNat s r₀
    let c1a : ZMod m := if d.posSgn then (d.ca : ZMod m) else -(d.ca : ZMod m)
    let c1y : ZMod 3 := if d.posSgn then (d.cy : ZMod 3) else -(d.cy : ZMod 3)
    let i_val : ZMod 3 := ysum - c1y
    let i_fin : Fin 3 := ⟨i_val.val, i_val.val_lt⟩
    let i : ZMod 3 := (i_fin.1 : ZMod 3)
    have hi_c1y : i + c1y = ysum := by
      have hi_eq : i = ysum - c1y := ZMod.natCast_zmod_val i_val
      rw [hi_eq, sub_add_cancel]
    have hsa_c1a : (d.sa : ZMod m) + c1a = asum := by
      have hb := (miraclePairNat_bounds s r₀).2.2.2.2.2.2.2
      have hta_cast : (d.ta : ZMod m) = asum := by dsimp only [d]; rw [hta, ZMod.natCast_zmod_val]
      rw [← hta_cast]; dsimp only [c1a, d]
      cases hpos : (miraclePairNat s r₀).posSgn
      · rw [hpos] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
        have hc := congrArg (Nat.cast (R := ZMod m)) hb
        rw [Nat.cast_add] at hc; rw [← hc]; ring
      · rw [hpos] at hb; simp only [↓reduceIte] at hb ⊢
        have hc := congrArg (Nat.cast (R := ZMod m)) hb
        rwa [Nat.cast_add] at hc
    let ir : Fin 3 × Fin (2 * (s + 1) + 1) := (i_fin, r₀)
    obtain ⟨hsa_sum, hsy_sum, hse_sum⟩ := hcyc_sum i
    rw [← hsa_c1a] at hsa_sum; rw [← hi_c1y] at hsy_sum
    have hx2 : (pt (i + 2)).1 = (d.sa : ZMod m) - ((pt i).1 - c1a) - (pt (i + 1)).1 := by
      calc (pt (i + 2)).1
          = ((pt i).1 + (pt (i + 1)).1 + (pt (i + 2)).1) - (pt i).1 - (pt (i + 1)).1 := by ring
        _ = ((d.sa : ZMod m) + c1a) - (pt i).1 - (pt (i + 1)).1 := by rw [hsa_sum]
        _ = (d.sa : ZMod m) - ((pt i).1 - c1a) - (pt (i + 1)).1 := by ring
    have hy2 : (pt (i + 2)).2.1 = i - ((pt i).2.1 - c1y) - (pt (i + 1)).2.1 := by
      calc (pt (i + 2)).2.1
          = ((pt i).2.1 + (pt (i + 1)).2.1 + (pt (i + 2)).2.1) - (pt i).2.1 -
              (pt (i + 1)).2.1 := by ring
        _ = (i + c1y) - (pt i).2.1 - (pt (i + 1)).2.1 := by rw [hsy_sum]
        _ = i - ((pt i).2.1 - c1y) - (pt (i + 1)).2.1 := by ring
    rcases zmod2_dich (pt i).2.2 with hfi0 | hfi1
    · let ayw := (((pt i).1, (pt i).2.1), pt (i + 1))
      refine ⟨subFourCosetB2 s ir ayw, mem_b2 ir ayw,
        hmem_all i ?_ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ?_⟩
      · have hpti : pt i = ((pt i).1, ((pt i).2.1, (0 : ZMod 2))) :=
          Prod.ext rfl (Prod.ext rfl hfi0)
        rw [hpti]; exact mem_insert_self _ _
      · have hpt2 : pt (i + 2) = ((d.sa : ZMod m) - ((pt i).1 - c1a) - (pt (i + 1)).1,
            (i - ((pt i).2.1 - c1y) - (pt (i + 1)).2.1, 1 - (pt (i + 1)).2.2)) :=
          Prod.ext hx2 (Prod.ext hy2 ((subFour_zmod2_third hse_sum).2.2.1 he1 hfi0))
        rw [hpt2]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · let ayw := (((pt i).1 - c1a, (pt i).2.1 - c1y), pt (i + 1))
      refine ⟨subFourCosetB1 s ir ayw, mem_b1 ir ayw,
        hmem_all i ?_ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ?_⟩
      · have hpti : pt i = ((pt i).1 - c1a + c1a, ((pt i).2.1 - c1y + c1y, (1 : ZMod 2))) :=
          Prod.ext (sub_add_cancel _ _).symm (Prod.ext (sub_add_cancel _ _).symm hfi1)
        rw [hpti]; exact mem_insert_of_mem (mem_insert_self _ _)
      · have hpt2 : pt (i + 2) = ((d.sa : ZMod m) - ((pt i).1 - c1a) - (pt (i + 1)).1,
            (i - ((pt i).2.1 - c1y) - (pt (i + 1)).2.1, -(pt (i + 1)).2.2)) :=
          Prod.ext hx2 (Prod.ext hy2 ((subFour_zmod2_third hse_sum).2.2.2 he1 hfi1))
        rw [hpt2]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))

private lemma isSteinerQuadruple_sqsSubFourProdBlocks (s : ℕ)
    {B₀ : Finset (Finset (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))))}
    (hB₀ : IsSteinerQuadruple (2 + 6 * (2 * (s + 1 + 1))) B₀) :
    IsSteinerQuadruple (2 + 18 * (2 * (s + 1 + 1))) (sqsSubFourProdBlocks s B₀) := by
  let m := 2 * (s + 1 + 1)
  have hcard : Fintype.card (Fin 2 ⊕ ((ZMod m × (ZMod 3 × ZMod 2)) × ZMod 3)) = 2 + 18 * m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    ring
  refine isSteinerQuadruple_of_card_le_and_exists_block hcard
    (fun _ hγ ↦ card_block_sqsSubFourProdBlocks s hB₀ hγ)
    (twentyFour_mul_card_sqsSubFourProdBlocks_le s hB₀) ?_
  have hcov_same_level : ∀ (i : ZMod 3)
      (x₀ y₀ z₀ : Fin 2 ⊕ (ZMod m × (ZMod 3 × ZMod 2))),
      x₀ ≠ y₀ → x₀ ≠ z₀ → y₀ ≠ z₀ →
      ∃ γ ∈ sqsSubFourProdBlocks s B₀,
        subFourLevelEmb s i x₀ ∈ γ ∧ subFourLevelEmb s i y₀ ∈ γ ∧
          subFourLevelEmb s i z₀ ∈ γ := by
    intro i x₀ y₀ z₀ hxy hxz hyz
    obtain ⟨β, ⟨hβ, hx, hy, hz⟩, _⟩ := hB₀.existsUnique_block hxy hxz hyz
    refine ⟨β.map (subFourLevelEmb s i), ?_,
      mem_map_of_mem _ hx, mem_map_of_mem _ hy, mem_map_of_mem _ hz⟩
    dsimp only [sqsSubFourProdBlocks]
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ hβ⟩)))))
  have hcov_two_one : ∀ {l l' : ZMod 3} (hll' : l' ≠ l)
      {w₀ w₁ : ZMod m × (ZMod 3 × ZMod 2)} (hw : w₀ ≠ w₁) (w' : ZMod m × (ZMod 3 × ZMod 2)),
      ∃ γ ∈ sqsSubFourProdBlocks s B₀,
        Sum.inr (w₀, l) ∈ γ ∧ Sum.inr (w₁, l) ∈ γ ∧ Sum.inr (w', l') ∈ γ := by
    intro l l' hll' w₀ w₁ hw w'
    by_cases ha : w₀.1 = w₁.1
    · rcases w₀ with ⟨a₀, p₀⟩
      rcases w₁ with ⟨a₁, p₁⟩
      dsimp only at ha
      subst ha
      exact subFour_same_a_two_one_cover B₀ a₀ w'.1 hll' (fun h ↦ hw (Prod.ext rfl h)) w'.2
    · exact subFour_diff_a_two_one_cover B₀ hll' ha w'
  have hcov_three_w : ∀ (p₁ p₂ p₃ : (ZMod m × (ZMod 3 × ZMod 2)) × ZMod 3),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ∃ γ ∈ sqsSubFourProdBlocks s B₀,
        Sum.inr p₁ ∈ γ ∧ Sum.inr p₂ ∈ γ ∧ Sum.inr p₃ ∈ γ := by
    intro ⟨q₁, l₁⟩ ⟨q₂, l₂⟩ ⟨q₃, l₃⟩ h12 h13 h23
    by_cases hl12 : l₁ = l₂
    · subst hl12
      have hq12 : q₁ ≠ q₂ := fun h ↦ h12 (Prod.ext h rfl)
      by_cases hl13 : l₁ = l₃
      · subst hl13
        exact hcov_same_level l₁ (Sum.inr q₁) (Sum.inr q₂) (Sum.inr q₃)
          (Sum.inr_injective.ne hq12)
          (Sum.inr_injective.ne fun h ↦ h13 (Prod.ext h rfl))
          (Sum.inr_injective.ne fun h ↦ h23 (Prod.ext h rfl))
      · exact hcov_two_one (Ne.symm hl13) hq12 q₃
    · by_cases hl13 : l₁ = l₃
      · subst hl13
        obtain ⟨γ, hγ, h1, h3, h2⟩ :=
          hcov_two_one (Ne.symm hl12) (fun h ↦ h13 (Prod.ext h rfl)) q₂
        exact ⟨γ, hγ, h1, h2, h3⟩
      · by_cases hl23 : l₂ = l₃
        · subst hl23
          obtain ⟨γ, hγ, h2, h3, h1⟩ := hcov_two_one hl12 (fun h ↦ h23 (Prod.ext h rfl)) q₁
          exact ⟨γ, hγ, h1, h2, h3⟩
        · let f : ZMod 3 → ZMod m × (ZMod 3 × ZMod 2) := fun l ↦
            if l == l₁ then q₁ else if l == l₂ then q₂ else q₃
          have htrans : ∃ γ ∈ sqsSubFourProdBlocks s B₀,
              Sum.inr (f 0, 0) ∈ γ ∧ Sum.inr (f 1, 1) ∈ γ ∧ Sum.inr (f 2, 2) ∈ γ := by
            by_cases ha0 : (f 0).1 + (f 1).1 + (f 2).1 = 0
            · exact subFour_transversal_zero_a_cover B₀ ha0
            · exact subFour_transversal_nonzero_a_cover B₀ ha0
          obtain ⟨γ, hγ, h0, h1, h2⟩ := htrans
          have hfl : ∀ l : ZMod 3, Sum.inr (f l, l) ∈ γ := fun l ↦ by
            rcases zmod3_dich l with rfl | rfl | rfl
            · exact h0
            · exact h1
            · exact h2
          have hf1 : f l₁ = q₁ := by simp [f]
          have hf2 : f l₂ = q₂ := by simp [f, beq_iff_eq, Ne.symm hl12]
          have hf3 : f l₃ = q₃ := by simp [f, beq_iff_eq, Ne.symm hl13, Ne.symm hl23]
          exact ⟨γ, hγ, hf1 ▸ hfl l₁, hf2 ▸ hfl l₂, hf3 ▸ hfl l₃⟩
  intro x y z hxy hxz hyz
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        exfalso
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hxy hxz hyz
      | inr pl =>
        exact hcov_same_level pl.2 (Sum.inl a) (Sum.inl b) (Sum.inr pl.1)
          (fun h ↦ hxy (congrArg Sum.inl (Sum.inl.inj h))) Sum.inl_ne_inr Sum.inl_ne_inr
    | inr pl =>
      cases z with
      | inl c =>
        obtain ⟨γ, hγ, ha, hc, hp⟩ := hcov_same_level pl.2 (Sum.inl a) (Sum.inl c) (Sum.inr pl.1)
          (fun h ↦ hxz (congrArg Sum.inl (Sum.inl.inj h))) Sum.inl_ne_inr Sum.inl_ne_inr
        exact ⟨γ, hγ, ha, hp, hc⟩
      | inr qm =>
        rcases qm with ⟨q, m'⟩
        by_cases hlm : pl.2 = m'
        · subst hlm
          have hpq : pl.1 ≠ q := fun h ↦ hyz (congrArg Sum.inr (Prod.ext h rfl))
          exact hcov_same_level pl.2 (Sum.inl a) (Sum.inr pl.1)
            (Sum.inr q) Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne hpq)
        · exact subFour_u_two_levels_cover B₀ a pl.1 q hlm
  | inr pl =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        obtain ⟨γ, hγ, hb, hc, hp⟩ := hcov_same_level pl.2 (Sum.inl b) (Sum.inl c) (Sum.inr pl.1)
          (fun h ↦ hyz (congrArg Sum.inl (Sum.inl.inj h))) Sum.inl_ne_inr Sum.inl_ne_inr
        exact ⟨γ, hγ, hp, hb, hc⟩
      | inr qm =>
        rcases qm with ⟨q, m'⟩
        by_cases hlm : pl.2 = m'
        · subst hlm
          have hpq : pl.1 ≠ q := fun h ↦ hxz (congrArg Sum.inr (Prod.ext h rfl))
          obtain ⟨γ, hγ, hb, hp, hq⟩ := hcov_same_level pl.2 (Sum.inl b) (Sum.inr pl.1)
            (Sum.inr q) Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne hpq)
          exact ⟨γ, hγ, hp, hb, hq⟩
        · obtain ⟨γ, hγ, hb, hp, hq⟩ := subFour_u_two_levels_cover B₀ b pl.1 q hlm
          exact ⟨γ, hγ, hp, hb, hq⟩
    | inr qm =>
      cases z with
      | inl c =>
        rcases qm with ⟨q, m'⟩
        by_cases hlm : pl.2 = m'
        · subst hlm
          have hpq : pl.1 ≠ q := fun h ↦ hxy (congrArg Sum.inr (Prod.ext h rfl))
          obtain ⟨γ, hγ, hc, hp, hq⟩ := hcov_same_level pl.2 (Sum.inl c) (Sum.inr pl.1)
            (Sum.inr q) Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne hpq)
          exact ⟨γ, hγ, hp, hq, hc⟩
        · obtain ⟨γ, hγ, hc, hp, hq⟩ := subFour_u_two_levels_cover B₀ c pl.1 q hlm
          exact ⟨γ, hγ, hp, hq, hc⟩
      | inr rn =>
        exact hcov_three_w pl qm rn (fun h ↦ hxy (congrArg Sum.inr h))
          (fun h ↦ hxz (congrArg Sum.inr h)) (fun h ↦ hyz (congrArg Sum.inr h))

/-- **Existence Transfer `12 * (s + 2) + 2 ↦ 36 * (s + 2) + 2`**: given an `SQS(12 * (s + 2) + 2)`
on `Fin (12 * (s + 2) + 2)`, constructs an `SQS(36 * (s + 2) + 2)` on `Fin (36 * (s + 2) + 2)`. -/
theorem exists_isSteinerQuadruple_twelve_mul_add_two_triple (s : ℕ)
    {B : Finset (Finset (Fin (12 * (s + 2) + 2)))}
    (hB : IsSteinerQuadruple (12 * (s + 2) + 2) B) :
    ∃ B' : Finset (Finset (Fin (36 * (s + 2) + 2))), IsSteinerQuadruple (36 * (s + 2) + 2) B' := by
  have hcard_in : Fintype.card (Fin 2 ⊕ (ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2))) =
      12 * (s + 2) + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      ZMod.card, ZMod.card]
    ring
  obtain ⟨B₀, hB₀⟩ := (exists_isSteinerQuadruple_iff_fin hcard_in).mpr ⟨B, hB⟩
  have hv_in : 12 * (s + 2) + 2 = 2 + 6 * (2 * (s + 1 + 1)) := by ring
  rw [hv_in] at hB₀
  have hmain := isSteinerQuadruple_sqsSubFourProdBlocks s hB₀
  have hv_out : 2 + 18 * (2 * (s + 1 + 1)) = 36 * (s + 2) + 2 := by ring
  rw [hv_out] at hmain
  have hcard_out : Fintype.card (Fin 2 ⊕ ((ZMod (2 * (s + 1 + 1)) × (ZMod 3 × ZMod 2)) × ZMod 3)) =
      36 * (s + 2) + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    ring
  exact (exists_isSteinerQuadruple_iff_fin hcard_out).mp ⟨_, hmain⟩

end SubFourProductConstruction

end Finset
