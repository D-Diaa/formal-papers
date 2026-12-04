module

public import TauCeti.Algebra.Bigraded.Basic

import Mathlib.LinearAlgebra.Lagrange

/-!
# Canonical Pure Diagrams, Herzog–Kühl Divided Differences, and Diamond Exchange

This module constructs the variable-length degree-sequence poset, canonical rational pure diagrams,
Lagrange divided-difference Herzog–Kühl identities, and Boij–Söderberg diamond exchange identities
inside the rational bigraded Betti space `TauCeti.Bigraded.RatSeries = AddMonoidAlgebra ℚ (ℤ × ℤ)`:

1. **Variable-length degree sequences and the `+∞`-padded poset**: strictly increasing integer
   degree sequences `DegreeSeq` of arbitrary length `c ≥ 0` (`Σ c : ℕ, Fin (c + 1) ↪o ℤ`), their
   `+∞`-padded maps `DegreeSeq.padTop : ℕ → WithTop ℤ`, and the induced partial order `d ≤ d'`.
2. **Canonical rational pure diagrams and Herzog–Kühl equations**: the normalized pure diagram
   `pureDiagram d` with weights `pureDiagramWeight d.deg i = ∏_{r ≠ i} |d_r - d_i|⁻¹ > 0`, poset
   pivot separation (`exists_bidegree_coeff_pos_and_zero_of_lt`), and Herzog–Kühl moment equations
   deduced from Lagrange divided differences (`sum_eval_mul_coeff_pureDiagram`,
   `herzog_kuhl_pureDiagram`).
3. **Boij–Söderberg diamond exchange identities**: equal-length and codimension-drop truncation
   exchange identities across incomparable poset diamonds (`diamond_exchange_eq_len`,
   `diamond_exchange_trunc`).

## Main declarations

* `TauCeti.Bigraded.RatSeries`, `TauCeti.Bigraded.ofSeries`, `TauCeti.Bigraded.ofSeries_injective`:
  rational bigraded Betti space and canonical ring embedding from `TauCeti.Bigraded.Series`.
* `TauCeti.Bigraded.DegreeSeq`, `TauCeti.Bigraded.DegreeSeq.padTop`,
  `TauCeti.Bigraded.DegreeSeq.le_iff`, `TauCeti.Bigraded.DegreeSeq.lt_iff_exists`: variable-length
  strictly increasing degree sequences and their `WithTop ℤ` partial order.
* `TauCeti.Bigraded.pureDiagramWeight`, `TauCeti.Bigraded.pureDiagram`,
  `TauCeti.Bigraded.exists_bidegree_coeff_pos_and_zero_of_lt`,
  `TauCeti.Bigraded.sum_eval_mul_coeff_pureDiagram`,
  `TauCeti.Bigraded.herzog_kuhl_pureDiagram`: canonical rational pure diagrams, poset pivot
  separation, and Herzog–Kühl moment identities.
* `TauCeti.Bigraded.diamond_eq_len_order`, `TauCeti.Bigraded.diamond_exchange_eq_len`,
  `TauCeti.Bigraded.diamond_trunc_order`, `TauCeti.Bigraded.diamond_exchange_trunc`:
  equal-length and truncation Boij–Söderberg diamond exchange identities.
-/

@[expose] public section

namespace TauCeti.Bigraded

open AddMonoidAlgebra

/-! ### Rational bigraded series and variable-length degree sequences -/

/-- The rational bigraded Betti space `ℚ[ℤ × ℤ]` of finitely supported rational tables. -/
abbrev RatSeries : Type := AddMonoidAlgebra ℚ (ℤ × ℤ)

/-- Canonical ring homomorphism embedding integral `TauCeti.Bigraded.Series` into `RatSeries`. -/
noncomputable def ofSeries : Series →+* RatSeries :=
  AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (Nat.castRingHom ℚ)

/-- Definitional equation for `ofSeries`. -/
theorem ofSeries_def : ofSeries = AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (Nat.castRingHom ℚ) := rfl

/-- The coefficient of `ofSeries P` at `g` is the rational cast of `P.coeff g`. -/
@[simp, grind =]
theorem coeff_ofSeries (P : Series) (g : ℤ × ℤ) :
    (ofSeries P).coeff g = (P.coeff g : ℚ) := by simp [ofSeries]

/-- `ofSeries` sends a monomial `single g n` to `single g (n : ℚ)`. -/
@[simp, grind =]
theorem ofSeries_single (g : ℤ × ℤ) (n : ℕ) :
    ofSeries (single g n) = single g (n : ℚ) := by simp [ofSeries]

/-- The canonical embedding `ofSeries : Series →+* RatSeries` is injective. -/
theorem ofSeries_injective : Function.Injective ofSeries := fun P Q hPQ ↦ by
  ext g; simpa using congrArg (fun R : RatSeries ↦ R.coeff g) hPQ

/-- A variable-length strictly increasing integer degree sequence `d = (d_0 < ⋯ < d_c)` of
homological length `c ≥ 0`, represented canonically as `Σ c : ℕ, Fin (c + 1) ↪o ℤ`. -/
@[ext]
structure DegreeSeq where
  /-- The underlying pair `(c, d)` of length `c : ℕ` and order embedding `Fin (c + 1) ↪o ℤ`. -/
  toSigma : Σ c : ℕ, Fin (c + 1) ↪o ℤ

namespace DegreeSeq

/-- Constructs a `DegreeSeq` of length `c` from an order embedding `Fin (c + 1) ↪o ℤ`. -/
def ofOrderEmbedding (c : ℕ) (d : Fin (c + 1) ↪o ℤ) : DegreeSeq := ⟨⟨c, d⟩⟩

/-- Definitional equation for `DegreeSeq.ofOrderEmbedding`. -/
theorem ofOrderEmbedding_def (c : ℕ) (d : Fin (c + 1) ↪o ℤ) :
    ofOrderEmbedding c d = ⟨⟨c, d⟩⟩ := rfl

/-- The homological length `c` of a degree sequence `(d_0 < ⋯ < d_c)`. -/
def len (d : DegreeSeq) : ℕ := d.toSigma.1

/-- Definitional equation for `DegreeSeq.len`. -/
theorem len_def (d : DegreeSeq) : d.len = d.toSigma.1 := rfl

/-- The strictly increasing degree map `Fin (d.len + 1) ↪o ℤ` of a degree sequence. -/
def deg (d : DegreeSeq) : Fin (d.len + 1) ↪o ℤ := d.toSigma.2

/-- Definitional equation for `DegreeSeq.deg`. -/
theorem deg_def (d : DegreeSeq) : d.deg = d.toSigma.2 := rfl

/-- The length of `ofOrderEmbedding c d` is `c`. -/
@[simp, grind =]
theorem len_ofOrderEmbedding (c : ℕ) (d : Fin (c + 1) ↪o ℤ) :
    (ofOrderEmbedding c d).len = c := rfl

/-- The degree map of `ofOrderEmbedding c d` is `d`. -/
@[simp, grind =]
theorem deg_ofOrderEmbedding (c : ℕ) (d : Fin (c + 1) ↪o ℤ) :
    (ofOrderEmbedding c d).deg = d := rfl

/-- Reconstructing a `DegreeSeq` from its length `d.len` and degree map `d.deg` yields `d`. -/
@[simp]
theorem ofOrderEmbedding_len_deg (d : DegreeSeq) : ofOrderEmbedding d.len d.deg = d := by
  rcases d with ⟨⟨_, _⟩⟩; rfl

/-- Constructs a `DegreeSeq` of length `c` from a strictly monotone map `Fin (c + 1) → ℤ`. -/
def ofStrictMono {c : ℕ} (f : Fin (c + 1) → ℤ) (hf : StrictMono f) : DegreeSeq :=
  ofOrderEmbedding c (OrderEmbedding.ofStrictMono f hf)

/-- Definitional equation for `DegreeSeq.ofStrictMono`. -/
theorem ofStrictMono_def {c : ℕ} (f : Fin (c + 1) → ℤ) (hf : StrictMono f) :
    ofStrictMono f hf = ofOrderEmbedding c (OrderEmbedding.ofStrictMono f hf) := rfl

/-- The length of `ofStrictMono f hf` is `c`. -/
@[simp, grind =]
theorem len_ofStrictMono {c : ℕ} (f : Fin (c + 1) → ℤ) (hf : StrictMono f) :
    (ofStrictMono f hf).len = c := rfl

/-- The degree map of `ofStrictMono f hf` is `OrderEmbedding.ofStrictMono f hf`. -/
@[simp, grind =]
theorem deg_ofStrictMono {c : ℕ} (f : Fin (c + 1) → ℤ) (hf : StrictMono f) :
    (ofStrictMono f hf).deg = OrderEmbedding.ofStrictMono f hf := rfl

/-- Applying the degree map of `ofStrictMono f hf` at `i` evaluates to `f i`. -/
theorem deg_ofStrictMono_apply {c : ℕ} (f : Fin (c + 1) → ℤ) (hf : StrictMono f)
    (i : Fin (c + 1)) : (ofStrictMono f hf).deg i = f i := rfl

/-- Evaluates `d.deg` along a length witness `hd : d.len = c` at `i : Fin (c + 1)`. -/
def degAt (d : DegreeSeq) {c : ℕ} (hd : d.len = c) (i : Fin (c + 1)) : ℤ :=
  d.deg (i.cast (congrArg (· + 1) hd.symm))

/-- Definitional equation for `DegreeSeq.degAt`. -/
theorem degAt_def (d : DegreeSeq) {c : ℕ} (hd : d.len = c) (i : Fin (c + 1)) :
    d.degAt hd i = d.deg (i.cast (congrArg (· + 1) hd.symm)) := rfl

/-- Evaluating `d.degAt` with `rfl` agrees with `d.deg`. -/
@[simp, grind =]
theorem degAt_rfl (d : DegreeSeq) (i : Fin (d.len + 1)) : d.degAt rfl i = d.deg i := rfl

/-- Evaluating `(ofOrderEmbedding c d).degAt` at `i` yields `d i`. -/
@[simp, grind =]
theorem degAt_ofOrderEmbedding {c : ℕ} (d : Fin (c + 1) ↪o ℤ)
    (h : (ofOrderEmbedding c d).len = c) (i : Fin (c + 1)) :
    (ofOrderEmbedding c d).degAt h i = d i := rfl

/-- Two degree sequences are equal when their lengths agree and their degree maps agree. -/
theorem eq_of_len_eq {d₁ d₂ : DegreeSeq} (hlen : d₁.len = d₂.len)
    (hdeg : ∀ i : Fin (d₁.len + 1), d₁.deg i = d₂.deg (i.cast (congrArg (· + 1) hlen))) :
    d₁ = d₂ := by
  rcases d₁ with ⟨⟨c₁, f₁⟩⟩; rcases d₂ with ⟨⟨c₂, f₂⟩⟩
  change c₁ = c₂ at hlen; subst hlen; congr 2; ext i; exact hdeg i

/-- The `+∞`-padded extension `ℕ → WithTop ℤ` of a degree sequence, sending `i ≤ d.len` to
`(d.deg i : WithTop ℤ)` and `i > d.len` to `⊤`. -/
def padTop (d : DegreeSeq) (i : ℕ) : WithTop ℤ :=
  if h : i ≤ d.len then (d.deg ⟨i, Nat.lt_succ_of_le h⟩ : WithTop ℤ) else ⊤

/-- Definitional equation for `DegreeSeq.padTop`. -/
theorem padTop_def (d : DegreeSeq) (i : ℕ) :
    d.padTop i = if h : i ≤ d.len then (d.deg ⟨i, Nat.lt_succ_of_le h⟩ : WithTop ℤ) else ⊤ := rfl

/-- For `i ≤ d.len`, `d.padTop i` is the integer degree `d.deg i` coerced to `WithTop ℤ`. -/
@[simp, grind =]
theorem padTop_of_le {d : DegreeSeq} {i : ℕ} (h : i ≤ d.len) :
    d.padTop i = (d.deg ⟨i, Nat.lt_succ_of_le h⟩ : WithTop ℤ) := by simp [padTop, h]

/-- On an index `i : Fin (d.len + 1)`, `d.padTop i` equals `(d.deg i : WithTop ℤ)`. -/
@[simp, grind =]
theorem padTop_fin (d : DegreeSeq) (i : Fin (d.len + 1)) :
    d.padTop i.1 = (d.deg i : WithTop ℤ) := padTop_of_le (Nat.le_of_lt_succ i.2)

/-- For `i > d.len`, `d.padTop i` equals `⊤`. -/
@[simp, grind =]
theorem padTop_of_gt {d : DegreeSeq} {i : ℕ} (h : d.len < i) : d.padTop i = ⊤ := by
  simp [padTop, Nat.not_le.mpr h]

/-- `d.padTop i = ⊤` if and only if `d.len < i`. -/
@[simp, grind =]
theorem padTop_eq_top_iff {d : DegreeSeq} {i : ℕ} : d.padTop i = ⊤ ↔ d.len < i := by
  rw [padTop_def]; split_ifs with h
  · simp [Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

/-- `d.padTop i ≠ ⊤` if and only if `i ≤ d.len`. -/
@[grind =]
theorem padTop_ne_top_iff {d : DegreeSeq} {i : ℕ} : d.padTop i ≠ ⊤ ↔ i ≤ d.len := by
  rw [ne_eq, padTop_eq_top_iff, not_lt]

/-- A degree sequence is uniquely determined by its `+∞`-padded function `ℕ → WithTop ℤ`. -/
theorem padTop_injective : Function.Injective padTop := by
  intro d₁ d₂ hpad
  have hlen : d₁.len = d₂.len := le_antisymm
    (by rw [← padTop_ne_top_iff, ← congrFun hpad d₁.len, padTop_ne_top_iff])
    (by rw [← padTop_ne_top_iff, congrFun hpad d₂.len, padTop_ne_top_iff])
  refine eq_of_len_eq hlen fun i ↦ ?_
  have hi := congrFun hpad i.1
  rw [padTop_fin, padTop_of_le (hlen ▸ Nat.le_of_lt_succ i.2), WithTop.coe_eq_coe] at hi
  exact hi

/-- Componentwise partial order on `DegreeSeq` lifted along `padTop : ℕ → WithTop ℤ`. -/
instance instPartialOrder : PartialOrder DegreeSeq :=
  PartialOrder.lift padTop padTop_injective

/-- Definitional characterization of `d ≤ d'` via `padTop`. -/
theorem le_def {d d' : DegreeSeq} : d ≤ d' ↔ ∀ i : ℕ, d.padTop i ≤ d'.padTop i := Iff.rfl

/-- Explicit characterization of `d ≤ d'` on variable-length degree sequences. -/
@[grind =]
theorem le_iff {d d' : DegreeSeq} :
    d ≤ d' ↔ ∃ h : d'.len ≤ d.len,
      ∀ i : Fin (d'.len + 1), d.deg (Fin.castLE (Nat.add_le_add_right h 1) i) ≤ d'.deg i := by
  rw [le_def]; constructor
  · intro hle
    have hlen : d'.len ≤ d.len := by
      by_contra hlt
      have htop : d.padTop d'.len = ⊤ := padTop_of_gt (Nat.lt_of_not_ge hlt)
      exact (padTop_ne_top_iff.mpr le_rfl) (top_unique (htop ▸ hle d'.len))
    refine ⟨hlen, fun i ↦ ?_⟩
    have hi := hle i.1
    rw [padTop_of_le (le_trans (Nat.le_of_lt_succ i.2) hlen), padTop_fin, WithTop.coe_le_coe] at hi
    exact hi
  · rintro ⟨hlen, hdeg⟩ i
    by_cases hi' : i ≤ d'.len
    · rw [padTop_of_le (le_trans hi' hlen), padTop_of_le hi', WithTop.coe_le_coe]
      exact hdeg ⟨i, Nat.lt_succ_of_le hi'⟩
    · rw [padTop_of_gt (Nat.lt_of_not_ge hi')]; exact le_top

/-- If `d ≤ d'` in `DegreeSeq`, then `d'.len ≤ d.len`. -/
theorem len_le_of_le {d d' : DegreeSeq} (h : d ≤ d') : d'.len ≤ d.len := (le_iff.mp h).1

/-- If `d ≤ d'` in `DegreeSeq`, then `d` lies componentwise below `d'` on all indices of `d'`. -/
theorem deg_castLE_le_of_le {d d' : DegreeSeq} (h : d ≤ d') (i : Fin (d'.len + 1)) :
    d.deg (Fin.castLE (Nat.add_le_add_right (len_le_of_le h) 1) i) ≤ d'.deg i :=
  (le_iff.mp h).2 i

/-- Strict inequality `d < d'` holds iff `d ≤ d'` and either `d'.len < d.len` or some shared
column `0 ≤ i ≤ d'.len` satisfies `d_i < d'_i`. -/
theorem lt_iff_exists {d d' : DegreeSeq} :
    d < d' ↔ ∃ h : d'.len ≤ d.len,
      (∀ i : Fin (d'.len + 1), d.deg (Fin.castLE (Nat.add_le_add_right h 1) i) ≤ d'.deg i) ∧
        (d'.len < d.len ∨
          ∃ i : Fin (d'.len + 1), d.deg (Fin.castLE (Nat.add_le_add_right h 1) i) < d'.deg i) := by
  rw [lt_iff_le_and_ne]; constructor
  · rintro ⟨hle, hne⟩
    obtain ⟨hlen, hdeg⟩ := le_iff.mp hle
    refine ⟨hlen, hdeg, ?_⟩
    rcases lt_or_eq_of_le hlen with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ?_
      by_contra! hall
      refine hne (eq_of_len_eq heq.symm fun i ↦ ?_)
      let i' : Fin (d'.len + 1) := i.cast (congrArg (· + 1) heq.symm)
      have hcast : Fin.castLE (Nat.add_le_add_right hlen 1) i' = i := by ext; rfl
      exact le_antisymm (hcast ▸ hdeg i') (hcast ▸ hall i')
  · rintro ⟨hlen, hdeg, hstrict⟩
    refine ⟨le_iff.mpr ⟨hlen, hdeg⟩, fun heq ↦ ?_⟩
    subst heq
    rcases hstrict with hlt | ⟨i, hlt⟩
    · exact lt_irrefl _ hlt
    · simp at hlt

end DegreeSeq

/-! ### Canonical rational pure diagrams and Herzog–Kühl equations -/

/-- The canonical Boij–Söderberg weight `∏_{r ≠ i} |d_r - d_i|⁻¹` at homological index `i`. -/
def pureDiagramWeight {c : ℕ} (d : Fin (c + 1) → ℤ) (i : Fin (c + 1)) : ℚ :=
  ∏ r ∈ Finset.univ.erase i, (|(d r : ℚ) - d i|)⁻¹

/-- Definitional equation for `pureDiagramWeight`. -/
theorem pureDiagramWeight_def {c : ℕ} (d : Fin (c + 1) → ℤ) (i : Fin (c + 1)) :
    pureDiagramWeight d i = ∏ r ∈ Finset.univ.erase i, (|(d r : ℚ) - d i|)⁻¹ := rfl

/-- On a length-`0` degree sequence, the unique pure-diagram weight equals `1`. -/
@[simp, grind =]
theorem pureDiagramWeight_zero (d : Fin 1 → ℤ) (i : Fin 1) : pureDiagramWeight d i = 1 := by
  have heq : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
    ext j; simp [Fin.eq_zero i, Fin.eq_zero j]
  rw [pureDiagramWeight, heq, Finset.prod_empty]

/-- For any injective integer tuple `d`, every weight `pureDiagramWeight d i` is positive. -/
theorem pureDiagramWeight_pos {c : ℕ} {d : Fin (c + 1) → ℤ} (hd : Function.Injective d)
    (i : Fin (c + 1)) : 0 < pureDiagramWeight d i :=
  Finset.prod_pos fun _ hr ↦ inv_pos.mpr (abs_pos.mpr
    (sub_ne_zero.mpr (by exact_mod_cast hd.ne (Finset.mem_erase.mp hr).1)))

/-- Every pure-diagram weight of a `DegreeSeq` is strictly positive. -/
theorem DegreeSeq.pureDiagramWeight_pos (d : DegreeSeq) (i : Fin (d.len + 1)) :
    0 < pureDiagramWeight d.deg i := Bigraded.pureDiagramWeight_pos d.deg.injective i

/-- For strictly monotone `d : Fin (c + 1) → ℤ`, `pureDiagramWeight d i` equals
`(-1) ^ (c - i) * (∏_{r ≠ i} (d_i - d_r))⁻¹`. -/
theorem pureDiagramWeight_eq_signed_inv_prod {c : ℕ} {d : Fin (c + 1) → ℤ} (hd : StrictMono d)
    (i : Fin (c + 1)) :
    pureDiagramWeight d i =
      (-1 : ℚ) ^ (c - (i : ℕ)) * (∏ r ∈ Finset.univ.erase i, ((d i : ℚ) - d r))⁻¹ := by
  have hprod : (∏ r ∈ Finset.univ.erase i, |(d r : ℚ) - d i|) =
      (-1 : ℚ) ^ (c - (i : ℕ)) * ∏ r ∈ Finset.univ.erase i, ((d i : ℚ) - d r) := by
    have factor_eq : ∀ r ∈ Finset.univ.erase i,
        |(d r : ℚ) - d i| = (if i < r then (-1 : ℚ) else 1) * ((d i : ℚ) - d r) := fun r hr ↦ by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hr).1 with hlt | hgt
      · have hdlt : (d r : ℚ) < d i := by exact_mod_cast hd hlt
        simp [not_lt_of_gt hlt, abs_of_neg (sub_neg.mpr hdlt), neg_sub]
      · have hdgt : (d i : ℚ) < d r := by exact_mod_cast hd hgt
        simp [hgt, abs_of_pos (sub_pos.mpr hdgt)]
    rw [Finset.prod_congr rfl factor_eq, Finset.prod_mul_distrib]; congr 1
    have hfilt : (Finset.univ.erase i).filter (fun r ↦ i < r) = Finset.Ioi i := by
      ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_Ioi]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt, Finset.prod_const, Fin.card_Ioi]
    simp
  rw [pureDiagramWeight, Finset.prod_inv_distrib, hprod, mul_inv]; congr 1
  rw [← inv_pow, inv_neg, inv_one]

/-- The canonical rational pure diagram `π(d) ∈ RatSeries` of a degree sequence `d`. -/
noncomputable def pureDiagram (d : DegreeSeq) : RatSeries :=
  ∑ i : Fin (d.len + 1), single ((i : ℤ), d.deg i) (pureDiagramWeight d.deg i)

/-- Definitional equation for `pureDiagram`. -/
theorem pureDiagram_def (d : DegreeSeq) :
    pureDiagram d =
      ∑ i : Fin (d.len + 1), single ((i : ℤ), d.deg i) (pureDiagramWeight d.deg i) := rfl

/-- At bidegree `(i, d.deg i)`, `pureDiagram d` has coefficient `pureDiagramWeight d.deg i`. -/
@[simp, grind =]
theorem coeff_pureDiagram_at (d : DegreeSeq) (i : Fin (d.len + 1)) :
    (pureDiagram d).coeff ((i : ℤ), d.deg i) = pureDiagramWeight d.deg i := by
  rw [pureDiagram_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : ((j : ℤ), d.deg j) ≠ ((i : ℤ), d.deg i) := fun h ↦
      hji (Fin.ext (Int.ofNat.inj (Prod.mk.inj h).1))
    simp [hne]
  · simp

/-- `pureDiagram d` vanishes at any bidegree `g` not of the form `(i, d.deg i)`. -/
theorem coeff_pureDiagram_of_ne (d : DegreeSeq) (g : ℤ × ℤ)
    (hg : ∀ i : Fin (d.len + 1), g ≠ ((i : ℤ), d.deg i)) :
    (pureDiagram d).coeff g = 0 := by
  rw [pureDiagram_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : ((i : ℤ), d.deg i) ≠ g := (hg i).symm
  simp [hne]

/-- Explicit piecewise formula for `(pureDiagram d).coeff g` at an arbitrary bidegree `g`. -/
theorem coeff_pureDiagram_eq_ite (d : DegreeSeq) (g : ℤ × ℤ) :
    (pureDiagram d).coeff g =
      if h : 0 ≤ g.1 ∧ g.1.toNat ≤ d.len then
        if g.2 = d.deg ⟨g.1.toNat, Nat.lt_succ_of_le h.2⟩ then
          pureDiagramWeight d.deg ⟨g.1.toNat, Nat.lt_succ_of_le h.2⟩
        else 0
      else 0 := by
  rcases g with ⟨m, a⟩; dsimp only; split_ifs with h ha
  · let i : Fin (d.len + 1) := ⟨m.toNat, Nat.lt_succ_of_le h.2⟩
    have hpair : (m, a) = ((i : ℤ), d.deg i) := Prod.ext (Int.toNat_of_nonneg h.1).symm ha
    have hc := coeff_pureDiagram_at d i
    rwa [← hpair] at hc
  · refine coeff_pureDiagram_of_ne d (m, a) fun j hj ↦ ha ?_
    rcases Prod.mk.inj hj with ⟨hm, rfl⟩
    have hj_eq : j = ⟨m.toNat, Nat.lt_succ_of_le h.2⟩ := by ext; simp [hm]
    rw [← hj_eq]
  · refine coeff_pureDiagram_of_ne d (m, a) fun j hj ↦ h ?_
    rcases Prod.mk.inj hj with ⟨rfl, _⟩
    exact ⟨Int.natCast_nonneg j.1, by simpa using Nat.le_of_lt_succ j.2⟩

/-- At each bidegree `(i, d.deg i)` on its strand, `pureDiagram d` has strictly positive
coefficient. -/
theorem coeff_pureDiagram_pos (d : DegreeSeq) (i : Fin (d.len + 1)) :
    0 < (pureDiagram d).coeff ((i : ℤ), d.deg i) := by
  rw [coeff_pureDiagram_at]; exact d.pureDiagramWeight_pos i

/-- Every coefficient of `pureDiagram d` is nonnegative. -/
theorem coeff_pureDiagram_nonneg (d : DegreeSeq) (g : ℤ × ℤ) :
    0 ≤ (pureDiagram d).coeff g := by
  rw [coeff_pureDiagram_eq_ite]; split_ifs
  · exact (d.pureDiagramWeight_pos _).le
  · exact le_rfl
  · exact le_rfl

/-- The support of `pureDiagram d` is `{(i, d_i) | i : Fin (d.len + 1)}`. -/
@[simp, grind =]
theorem support_coeff_pureDiagram (d : DegreeSeq) :
    (pureDiagram d).coeff.support =
      Finset.univ.image (fun i : Fin (d.len + 1) ↦ ((i : ℤ), d.deg i)) := by
  ext g; rw [Finsupp.mem_support_iff, Finset.mem_image]
  exact ⟨fun hg ↦ by
      by_contra! hno
      exact hg (coeff_pureDiagram_of_ne d g fun i hi ↦ hno i (Finset.mem_univ i) hi.symm),
    fun ⟨i, _, hi⟩ ↦ hi ▸ ne_of_gt (coeff_pureDiagram_pos d i)⟩

/-- Every canonical rational pure diagram `pureDiagram d` is nonzero. -/
@[simp]
theorem pureDiagram_ne_zero (d : DegreeSeq) : pureDiagram d ≠ 0 := fun h ↦ by
  have h0 := coeff_pureDiagram_pos d 0; rw [h] at h0; simp at h0

/-- The pure-diagram assignment `d ↦ pureDiagram d` is injective on `DegreeSeq`. -/
theorem pureDiagram_injective : Function.Injective pureDiagram := by
  intro d₁ d₂ h
  have hsupp := congrArg (fun P : RatSeries ↦ P.coeff.support) h
  rw [support_coeff_pureDiagram, support_coeff_pureDiagram] at hsupp
  have hinj : ∀ d : DegreeSeq,
      Function.Injective (fun i : Fin (d.len + 1) ↦ ((i : ℤ), d.deg i)) :=
    fun _ _ _ hij ↦ Fin.ext (Int.ofNat.inj (Prod.mk.inj hij).1)
  have hcard := congrArg Finset.card hsupp
  rw [Finset.card_image_of_injective _ (hinj d₁), Finset.card_image_of_injective _ (hinj d₂),
    Finset.card_fin, Finset.card_fin] at hcard
  have hlen : d₁.len = d₂.len := Nat.succ.inj hcard
  refine DegreeSeq.eq_of_len_eq hlen fun i ↦ ?_
  have hmem : ((i : ℤ), d₁.deg i) ∈
      Finset.univ.image (fun j : Fin (d₂.len + 1) ↦ ((j : ℤ), d₂.deg j)) :=
    hsupp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  rcases Prod.mk.inj hj with ⟨hji, hdeg⟩
  exact hdeg.symm.trans (congrArg d₂.deg (Fin.ext (Int.ofNat.inj hji)))

/-- **Poset Pivot Separation Lemma**: whenever `d < d'`, there is an index `i : Fin (d.len + 1)`
where `(pureDiagram d).coeff (i, d_i) > 0` while `(pureDiagram d'')` vanishes at `(i, d_i)` for
every `d'' ≥ d'`. -/
theorem exists_bidegree_coeff_pos_and_zero_of_lt {d d' : DegreeSeq} (hlt : d < d') :
    ∃ i : Fin (d.len + 1),
      0 < (pureDiagram d).coeff ((i : ℤ), d.deg i) ∧
        ∀ d'' : DegreeSeq, d' ≤ d'' → (pureDiagram d'').coeff ((i : ℤ), d.deg i) = 0 := by
  obtain ⟨hlen, _, hcases⟩ := DegreeSeq.lt_iff_exists.mp hlt
  rcases hcases with hlen_lt | ⟨i', hdeg_lt⟩
  · refine ⟨Fin.last d.len, coeff_pureDiagram_pos d _, fun d'' hd'' ↦ ?_⟩
    have hd''_lt : d''.len < d.len := (DegreeSeq.len_le_of_le hd'').trans_lt hlen_lt
    refine coeff_pureDiagram_of_ne d'' _ fun j hj ↦ ?_
    have hj_eq : d.len = j.1 := Int.ofNat.inj (Prod.mk.inj hj).1
    exact absurd (hj_eq ▸ Nat.le_of_lt_succ j.2) (not_le.mpr hd''_lt)
  · let i : Fin (d.len + 1) := Fin.castLE (Nat.add_le_add_right hlen 1) i'
    refine ⟨i, coeff_pureDiagram_pos d i, fun d'' hd'' ↦ ?_⟩
    refine coeff_pureDiagram_of_ne d'' _ fun j hj ↦ ?_
    rcases Prod.mk.inj hj with ⟨hij, hdeg_eq⟩
    have hcast : Fin.castLE (Nat.add_le_add_right (DegreeSeq.len_le_of_le hd'') 1) j = i' :=
      Fin.ext (Int.ofNat.inj hij).symm
    have hle'' := DegreeSeq.deg_castLE_le_of_le hd'' j
    rw [hcast] at hle''
    exact lt_irrefl _ (hdeg_eq ▸ hdeg_lt.trans_le hle'')

/-- Divided-difference identity for `pureDiagram d` against any `P ∈ ℚ[X]` of degree
`< d.len + 1`. -/
theorem sum_eval_mul_coeff_pureDiagram (d : DegreeSeq) {P : Polynomial ℚ}
    (hP : P.degree < (d.len + 1 : ℕ)) :
    ∑ i : Fin (d.len + 1),
        (-1 : ℚ) ^ (i : ℕ) * P.eval (d.deg i : ℚ) * (pureDiagram d).coeff ((i : ℤ), d.deg i) =
      (-1 : ℚ) ^ d.len * P.coeff d.len := by
  let v : Fin (d.len + 1) → ℚ := fun i ↦ (d.deg i : ℚ)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (d.len + 1))) := fun _ _ _ _ hij ↦
    d.deg.injective (Rat.intCast_inj.mp hij)
  have hP' : P.degree < ((Finset.univ : Finset (Fin (d.len + 1))).card : WithBot ℕ) := by
    simpa using hP
  have hlag := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin (d.len + 1)))) hv_inj hP'
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hlag
  rw [hlag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_pureDiagram_at, pureDiagramWeight_eq_signed_inv_prod d.deg.strictMono i, div_eq_mul_inv]
  have hsign : ∀ k m : ℕ, m ≤ k → (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - m) = (-1 : ℚ) ^ m := by
    intro k m hmk; nth_rw 1 [(Nat.add_sub_of_le hmk).symm]
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  have hsq : (-1 : ℚ) ^ (d.len - (i : ℕ)) * (-1 : ℚ) ^ (d.len - (i : ℕ)) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (-1 : ℚ) ^ (i : ℕ) * P.eval (v i) *
        ((-1 : ℚ) ^ (d.len - (i : ℕ)) * (∏ r ∈ Finset.univ.erase i, (v i - v r))⁻¹)
      = ((-1 : ℚ) ^ d.len * (-1 : ℚ) ^ (d.len - (i : ℕ))) * (-1 : ℚ) ^ (d.len - (i : ℕ)) *
          P.eval (v i) * (∏ r ∈ Finset.univ.erase i, (v i - v r))⁻¹ := by
        rw [hsign d.len i.1 (Nat.le_of_lt_succ i.2)]; ring
    _ = (-1 : ℚ) ^ d.len * (P.eval (v i) * (∏ r ∈ Finset.univ.erase i, (v i - v r))⁻¹) := by
        rw [mul_assoc ((-1 : ℚ) ^ d.len), hsq, mul_one, mul_assoc]

/-- **Herzog–Kühl Equations for Canonical Pure Diagrams**: for `0 ≤ r ≤ d.len`,
`∑_{i = 0}^{d.len} (-1)^i d_i^r π_{i, d_i}(d) = 0` for `r < d.len` and `(-1)^{d.len}` for
`r = d.len`. -/
theorem herzog_kuhl_pureDiagram (d : DegreeSeq) {r : ℕ} (hr : r ≤ d.len) :
    ∑ i : Fin (d.len + 1),
        (-1 : ℚ) ^ (i : ℕ) * (d.deg i : ℚ) ^ r * (pureDiagram d).coeff ((i : ℤ), d.deg i) =
      if r = d.len then (-1 : ℚ) ^ d.len else 0 := by
  have hdeg : ((Polynomial.X : Polynomial ℚ) ^ r).degree < (d.len + 1 : ℕ) := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hr
  have h := sum_eval_mul_coeff_pureDiagram d hdeg
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  rw [h]; by_cases heq : r = d.len <;> simp [heq, eq_comm]

/-! ### Boij–Söderberg diamond exchange identities -/

section DiamondExchange

private lemma lt_of_eq_except {c : ℕ} {d₁ d₂ : Fin (c + 1) ↪o ℤ} (p : Fin (c + 1))
    (hagree : ∀ i, i ≠ p → d₂ i = d₁ i) (hlt : d₁ p < d₂ p) :
    (DegreeSeq.ofOrderEmbedding c d₁) < DegreeSeq.ofOrderEmbedding c d₂ := by
  rw [DegreeSeq.lt_iff_exists]
  refine ⟨le_rfl, fun i ↦ ?_, Or.inr ⟨p, hlt⟩⟩
  by_cases hip : i = p
  · exact hip ▸ hlt.le
  · exact (hagree i hip).symm.le

/-- Order and incomparability relations for an equal-length Boij–Söderberg diamond `(x, y, z, w)`
at distinct indices `p, q` with shifts `a_p < b_p` and `a_q < b_q`. -/
theorem diamond_eq_len_order {c : ℕ} {p q : Fin (c + 1)}
    {a_p b_p a_q b_q : ℤ} (h₁ : a_p < b_p) (h₃ : a_q < b_q)
    {x y z w : DegreeSeq} (hx : x.len = c) (hy : y.len = c) (hz : z.len = c) (hw : w.len = c)
    (hagree_y : ∀ i : Fin (c + 1), i ≠ p → i ≠ q → y.degAt hy i = x.degAt hx i)
    (hagree_z : ∀ i : Fin (c + 1), i ≠ p → i ≠ q → z.degAt hz i = x.degAt hx i)
    (hagree_w : ∀ i : Fin (c + 1), i ≠ p → i ≠ q → w.degAt hw i = x.degAt hx i)
    (hxp : x.degAt hx p = a_p) (hxq : x.degAt hx q = a_q)
    (hyp : y.degAt hy p = b_p) (hyq : y.degAt hy q = a_q)
    (hzp : z.degAt hz p = a_p) (hzq : z.degAt hz q = b_q)
    (hwp : w.degAt hw p = b_p) (hwq : w.degAt hw q = b_q) :
    x < y ∧ y < w ∧ x < z ∧ z < w ∧ ¬ y ≤ z ∧ ¬ z ≤ y := by
  rcases x with ⟨⟨cx, dx⟩⟩; rcases y with ⟨⟨cy, dy⟩⟩
  rcases z with ⟨⟨cz, dz⟩⟩; rcases w with ⟨⟨cw, dw⟩⟩
  change cx = c at hx; change cy = c at hy; change cz = c at hz; change cw = c at hw
  subst cx cy cz cw
  simp only [← DegreeSeq.ofOrderEmbedding_def, DegreeSeq.degAt_ofOrderEmbedding] at *
  refine ⟨lt_of_eq_except p (fun i hip ↦ by by_cases hiq : i = q <;> simp_all) (by omega),
    lt_of_eq_except q (fun i hiq ↦ by by_cases hip : i = p <;> simp_all) (by omega),
    lt_of_eq_except q (fun i hiq ↦ by by_cases hip : i = p <;> simp_all) (by omega),
    lt_of_eq_except p (fun i hip ↦ by by_cases hiq : i = q <;> simp_all) (by omega),
    fun hyz ↦ by have hp := (DegreeSeq.le_iff.mp hyz).2 p; change dy p ≤ dz p at hp; omega,
    fun hzy ↦ by have hq := (DegreeSeq.le_iff.mp hzy).2 q; change dz q ≤ dy q at hq; omega⟩

private lemma prod_erase_two {α M : Type*} [DecidableEq α] [CommMonoid M]
    {p q : α} (hpq : p ≠ q) (s : Finset α) (hp : p ∈ s) (hq : q ∈ s) (f : α → M) :
    ∏ r ∈ s, f r = f p * (f q * ∏ r ∈ (s.erase p).erase q, f r) := by
  rw [← Finset.mul_prod_erase s f hp,
    ← Finset.mul_prod_erase (s.erase p) f (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩)]

private lemma mul_abs_sub_inv_right {a b : ℤ} (hab : a < b) (u : ℚ) :
    ((b - a : ℚ)) * ((|(b : ℚ) - a|)⁻¹ * u) = u := by
  have hpos : (0 : ℚ) < (b : ℚ) - a := sub_pos.mpr (by exact_mod_cast hab)
  rw [abs_of_pos hpos, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]

private lemma mul_abs_sub_inv_left {a b : ℤ} (hab : a < b) (u : ℚ) :
    ((b - a : ℚ)) * ((|(a : ℚ) - b|)⁻¹ * u) = u := by
  rw [abs_sub_comm]; exact mul_abs_sub_inv_right hab u

private lemma diamond_pf_eq_len {u a_p b_p a_q b_q : ℚ}
    (hap : u - a_p ≠ 0) (hbp : u - b_p ≠ 0) (haq : u - a_q ≠ 0) (hbq : u - b_q ≠ 0) :
    (a_q - b_p) * ((u - b_p)⁻¹ * (u - a_q)⁻¹) + (b_q - a_p) * ((u - a_p)⁻¹ * (u - b_q)⁻¹) =
      (a_q - a_p) * ((u - a_p)⁻¹ * (u - a_q)⁻¹) +
        (b_q - b_p) * ((u - b_p)⁻¹ * (u - b_q)⁻¹) := by field_simp; ring

private lemma diamond_pf_trunc {u a_p b_p a_c : ℚ}
    (hac : a_c - u ≠ 0) (hap : u - a_p ≠ 0) (hbp : u - b_p ≠ 0) :
    (a_c - b_p) * (a_c - u)⁻¹ * (u - b_p)⁻¹ + (u - a_p)⁻¹ =
      (a_c - a_p) * (a_c - u)⁻¹ * (u - a_p)⁻¹ + (u - b_p)⁻¹ := by field_simp; ring

private lemma coeff_pureDiagram_of_not_bounds (d : DegreeSeq) {m a : ℤ}
    (hm : ¬ (0 ≤ m ∧ m.toNat ≤ d.len)) :
    (pureDiagram d).coeff (m, a) = 0 := by
  rw [coeff_pureDiagram_eq_ite]
  exact dite_eq_right_iff.mpr fun h ↦ (hm h).elim

private lemma coeff_pureDiagram_len_at {c : ℕ} (d : Fin (c + 1) ↪o ℤ) (i : Fin (c + 1)) (a : ℤ) :
    (pureDiagram (DegreeSeq.ofOrderEmbedding c d)).coeff ((i : ℤ), a) =
      if a = d i then pureDiagramWeight d i else 0 := by
  by_cases ha : a = d i
  · subst ha
    simp only [↓reduceIte]
    exact coeff_pureDiagram_at (DegreeSeq.ofOrderEmbedding c d) i
  · simp only [ha, ↓reduceIte]
    refine coeff_pureDiagram_of_ne _ _ fun j hj ↦ ha ?_
    rcases Prod.mk.inj hj with ⟨hij, rfl⟩
    exact congrArg d (Fin.ext (Int.ofNat.inj hij.symm))

/-- **Equal-Length Boij–Söderberg Diamond Exchange**: if `x, y, z, w` have common length `c`,
agree outside indices `p < q`, and realize `(a_p, a_q)`, `(b_p, a_q)`, `(a_p, b_q)`, `(b_p, b_q)`
with `a_p < b_p < a_q < b_q`, then
`(a_q - b_p) π(y) + (b_q - a_p) π(z) = (a_q - a_p) π(x) + (b_q - b_p) π(w)`. -/
theorem diamond_exchange_eq_len {c : ℕ} {p q : Fin (c + 1)} (hpq : p < q)
    {a_p b_p a_q b_q : ℤ} (h₁ : a_p < b_p) (h₂ : b_p < a_q) (h₃ : a_q < b_q)
    {x y z w : DegreeSeq} (hx : x.len = c) (hy : y.len = c) (hz : z.len = c) (hw : w.len = c)
    (hagree_y : ∀ i : Fin (c + 1), i ≠ p → i ≠ q → y.degAt hy i = x.degAt hx i)
    (hagree_z : ∀ i : Fin (c + 1), i ≠ p → i ≠ q → z.degAt hz i = x.degAt hx i)
    (hagree_w : ∀ i : Fin (c + 1), i ≠ p → i ≠ q → w.degAt hw i = x.degAt hx i)
    (hxp : x.degAt hx p = a_p) (hxq : x.degAt hx q = a_q)
    (hyp : y.degAt hy p = b_p) (hyq : y.degAt hy q = a_q)
    (hzp : z.degAt hz p = a_p) (hzq : z.degAt hz q = b_q)
    (hwp : w.degAt hw p = b_p) (hwq : w.degAt hw q = b_q) :
    ((a_q - b_p : ℚ)) • pureDiagram y + ((b_q - a_p : ℚ)) • pureDiagram z =
      ((a_q - a_p : ℚ)) • pureDiagram x + ((b_q - b_p : ℚ)) • pureDiagram w := by
  rcases x with ⟨⟨cx, dx⟩⟩; rcases y with ⟨⟨cy, dy⟩⟩
  rcases z with ⟨⟨cz, dz⟩⟩; rcases w with ⟨⟨cw, dw⟩⟩
  change cx = c at hx; change cy = c at hy; change cz = c at hz; change cw = c at hw
  subst cx cy cz cw
  simp only [← DegreeSeq.ofOrderEmbedding_def, DegreeSeq.degAt_ofOrderEmbedding] at *
  have hpq_ne : p ≠ q := ne_of_lt hpq
  let S : Finset (Fin (c + 1)) := (Finset.univ.erase p).erase q
  have hS_prod : ∀ (d₁ d₂ : Fin (c + 1) ↪o ℤ) (v : ℤ),
      (∀ r, r ≠ p → r ≠ q → d₁ r = d₂ r) →
      (∏ r ∈ S, (|(d₁ r : ℚ) - v|)⁻¹) = ∏ r ∈ S, (|(d₂ r : ℚ) - v|)⁻¹ := fun _ _ _ h ↦
    Finset.prod_congr rfl fun r hr ↦ by
      rw [h r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1]
  ext ⟨m, a⟩
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  by_cases hm : 0 ≤ m ∧ m.toNat ≤ c
  · let i : Fin (c + 1) := ⟨m.toNat, Nat.lt_succ_of_le hm.2⟩
    rw [← Int.toNat_of_nonneg hm.1,
      coeff_pureDiagram_len_at dy i, coeff_pureDiagram_len_at dz i,
      coeff_pureDiagram_len_at dx i, coeff_pureDiagram_len_at dw i]
    by_cases hip : i = p
    · rw [hip, hyp, hzp, hxp, hwp]
      have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq_ne.symm, Finset.mem_univ q⟩
      by_cases ha1 : a = a_p
      · subst a; simp only [ne_of_lt h₁, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [pureDiagramWeight, pureDiagramWeight,
          ← Finset.mul_prod_erase _ _ hq_mem, ← Finset.mul_prod_erase _ _ hq_mem,
          hzq, hzp, hxq, hxp, hS_prod dz dx a_p hagree_z,
          mul_abs_sub_inv_right ((h₁.trans h₂).trans h₃), mul_abs_sub_inv_right (h₁.trans h₂)]
      · by_cases ha2 : a = b_p
        · subst a; simp only [(ne_of_lt h₁).symm, ↓reduceIte, mul_zero, add_zero, zero_add]
          rw [pureDiagramWeight, pureDiagramWeight,
            ← Finset.mul_prod_erase _ _ hq_mem, ← Finset.mul_prod_erase _ _ hq_mem,
            hyq, hyp, hwq, hwp, hS_prod dy dx b_p hagree_y, hS_prod dw dx b_p hagree_w,
            mul_abs_sub_inv_right h₂, mul_abs_sub_inv_right (h₂.trans h₃)]
        · simp [ha1, ha2]
    · by_cases hiq : i = q
      · rw [hiq, hyq, hzq, hxq, hwq]
        have hp_mem : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hpq_ne, Finset.mem_univ p⟩
        have hS_eq : (Finset.univ.erase q).erase p = S := by ext r; simp [S, and_comm]
        by_cases ha1 : a = a_q
        · subst a; simp only [ne_of_lt h₃, ↓reduceIte, mul_zero, add_zero]
          rw [pureDiagramWeight, pureDiagramWeight,
            ← Finset.mul_prod_erase _ _ hp_mem, ← Finset.mul_prod_erase _ _ hp_mem, hS_eq,
            hyp, hyq, hxp, hxq, hS_prod dy dx a_q hagree_y,
            mul_abs_sub_inv_left h₂, mul_abs_sub_inv_left (h₁.trans h₂)]
        · by_cases ha2 : a = b_q
          · subst a; simp only [(ne_of_lt h₃).symm, ↓reduceIte, mul_zero, zero_add]
            rw [pureDiagramWeight, pureDiagramWeight,
              ← Finset.mul_prod_erase _ _ hp_mem, ← Finset.mul_prod_erase _ _ hp_mem, hS_eq,
              hzp, hzq, hwp, hwq, hS_prod dz dx b_q hagree_z, hS_prod dw dx b_q hagree_w,
              mul_abs_sub_inv_left ((h₁.trans h₂).trans h₃), mul_abs_sub_inv_left (h₂.trans h₃)]
          · simp [ha1, ha2]
      · rw [hagree_y i hip hiq, hagree_z i hip hiq, hagree_w i hip hiq]
        by_cases ha : a = dx i
        · subst a; simp only [↓reduceIte]
          rw [pureDiagramWeight_eq_signed_inv_prod dy.strictMono i,
            pureDiagramWeight_eq_signed_inv_prod dz.strictMono i,
            pureDiagramWeight_eq_signed_inv_prod dx.strictMono i,
            pureDiagramWeight_eq_signed_inv_prod dw.strictMono i,
            hagree_y i hip hiq, hagree_z i hip hiq, hagree_w i hip hiq]
          have hp_m : p ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hip, Finset.mem_univ p⟩
          have hq_m : q ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hiq, Finset.mem_univ q⟩
          rw [prod_erase_two hpq_ne _ hp_m hq_m, prod_erase_two hpq_ne _ hp_m hq_m,
            prod_erase_two hpq_ne _ hp_m hq_m, prod_erase_two hpq_ne _ hp_m hq_m,
            hyp, hyq, hzp, hzq, hxp, hxq, hwp, hwq]
          let T := ((Finset.univ.erase i).erase p).erase q
          have hT : ∀ dD : Fin (c + 1) ↪o ℤ, (∀ r, r ≠ p → r ≠ q → dD r = dx r) →
              (∏ r ∈ T, ((dx i : ℚ) - dD r)) = ∏ r ∈ T, ((dx i : ℚ) - dx r) := fun dD h ↦
            Finset.prod_congr rfl fun r hr ↦ by
              rw [h r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1]
          rw [hT dy hagree_y, hT dz hagree_z, hT dw hagree_w]
          have hpf := diamond_pf_eq_len (u := (dx i : ℚ))
            (a_p := a_p) (b_p := b_p) (a_q := a_q) (b_q := b_q)
            (by rw [← hxp]; exact sub_ne_zero.mpr (by exact_mod_cast dx.injective.ne hip))
            (by rw [← hagree_y i hip hiq, ← hyp];
                exact sub_ne_zero.mpr (by exact_mod_cast dy.injective.ne hip))
            (by rw [← hxq]; exact sub_ne_zero.mpr (by exact_mod_cast dx.injective.ne hiq))
            (by rw [← hagree_z i hip hiq, ← hzq];
                exact sub_ne_zero.mpr (by exact_mod_cast dz.injective.ne hiq))
          set prodT : ℚ := (∏ r ∈ T, ((dx i : ℚ) - dx r))⁻¹
          simp only [mul_inv]
          calc
            (a_q - b_p : ℚ) * ((-1 : ℚ) ^ (c - i.1) *
                (((dx i : ℚ) - b_p)⁻¹ * (((dx i : ℚ) - a_q)⁻¹ * prodT))) +
              (b_q - a_p : ℚ) * ((-1 : ℚ) ^ (c - i.1) *
                (((dx i : ℚ) - a_p)⁻¹ * (((dx i : ℚ) - b_q)⁻¹ * prodT)))
              = ((-1 : ℚ) ^ (c - i.1) * prodT) *
                  ((a_q - b_p : ℚ) * (((dx i : ℚ) - b_p)⁻¹ * ((dx i : ℚ) - a_q)⁻¹) +
                    (b_q - a_p : ℚ) * (((dx i : ℚ) - a_p)⁻¹ * ((dx i : ℚ) - b_q)⁻¹)) := by ring
            _ = ((-1 : ℚ) ^ (c - i.1) * prodT) *
                  ((a_q - a_p : ℚ) * (((dx i : ℚ) - a_p)⁻¹ * ((dx i : ℚ) - a_q)⁻¹) +
                    (b_q - b_p : ℚ) * (((dx i : ℚ) - b_p)⁻¹ * ((dx i : ℚ) - b_q)⁻¹)) := by rw [hpf]
            _ = (a_q - a_p : ℚ) * ((-1 : ℚ) ^ (c - i.1) *
                (((dx i : ℚ) - a_p)⁻¹ * (((dx i : ℚ) - a_q)⁻¹ * prodT))) +
              (b_q - b_p : ℚ) * ((-1 : ℚ) ^ (c - i.1) *
                (((dx i : ℚ) - b_p)⁻¹ * (((dx i : ℚ) - b_q)⁻¹ * prodT))) := by ring
        · simp [ha]
  · rw [coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding c dy) hm,
      coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding c dz) hm,
      coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding c dx) hm,
      coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding c dw) hm,
      mul_zero, mul_zero, mul_zero, mul_zero]

/-- Order and incomparability relations for a codimension-drop truncation Boij–Söderberg diamond
`(x, y, z, w)` where `x, y` have length `c ≥ 1` and `z, w` truncate to length `c - 1`. -/
theorem diamond_trunc_order {c : ℕ} (hc : 1 ≤ c) {p : Fin c}
    {a_p b_p : ℤ} (h₁ : a_p < b_p)
    {x y z w : DegreeSeq} (hx : x.len = c) (hy : y.len = c)
    (hz : z.len = c - 1) (hw : w.len = c - 1)
    (hagree_xy : ∀ i : Fin (c + 1), i ≠ p.castSucc → y.degAt hy i = x.degAt hx i)
    (hxp : x.degAt hx p.castSucc = a_p) (hyp : y.degAt hy p.castSucc = b_p)
    (hz_trunc : ∀ i : Fin c, z.deg (i.cast (by omega)) = x.degAt hx i.castSucc)
    (hw_trunc : ∀ i : Fin c, w.deg (i.cast (by omega)) = y.degAt hy i.castSucc) :
    x < y ∧ x < z ∧ y < w ∧ z < w ∧ ¬ y ≤ z ∧ ¬ z ≤ y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rcases x with ⟨⟨cx, dx⟩⟩; rcases y with ⟨⟨cy, dy⟩⟩
  rcases z with ⟨⟨cz, dz⟩⟩; rcases w with ⟨⟨cw, dw⟩⟩
  change cx = k + 1 at hx; change cy = k + 1 at hy; change cz = k at hz; change cw = k at hw
  subst cx cy cz cw
  simp only [← DegreeSeq.ofOrderEmbedding_def, DegreeSeq.degAt_ofOrderEmbedding,
    DegreeSeq.deg_ofOrderEmbedding] at *
  change ∀ i : Fin (k + 1), dz i = dx i.castSucc at hz_trunc
  change ∀ i : Fin (k + 1), dw i = dy i.castSucc at hw_trunc
  refine ⟨lt_of_eq_except p.castSucc hagree_xy (by omega),
    DegreeSeq.lt_iff_exists.mpr
      ⟨Nat.le_succ k, fun i ↦ (hz_trunc i).ge, Or.inl (Nat.lt_succ_self k)⟩,
    DegreeSeq.lt_iff_exists.mpr
      ⟨Nat.le_succ k, fun i ↦ (hw_trunc i).ge, Or.inl (Nat.lt_succ_self k)⟩,
    lt_of_eq_except p (fun i hip ↦ by
      rw [hw_trunc i, hz_trunc i]; exact hagree_xy i.castSucc (mt Fin.castSucc_inj.mp hip))
      (by rw [hz_trunc p, hw_trunc p, hxp, hyp]; exact h₁),
    fun hyz ↦ by
      have hp := (DegreeSeq.le_iff.mp hyz).2 p
      change dy p.castSucc ≤ dz p at hp; rw [hz_trunc p, hyp, hxp] at hp; omega,
    fun hzy ↦ by have hlen := DegreeSeq.len_le_of_le hzy; change k + 1 ≤ k at hlen; omega⟩

private lemma prod_univ_erase_castSucc {k : ℕ} (i : Fin (k + 1)) (f : Fin (k + 2) → ℚ) :
    ∏ r ∈ (Finset.univ : Finset (Fin (k + 2))).erase i.castSucc, f r =
      f (Fin.last (k + 1)) * ∏ r ∈ (Finset.univ : Finset (Fin (k + 1))).erase i, f r.castSucc := by
  have hlast : Fin.last (k + 1) ∈ (Finset.univ : Finset (Fin (k + 2))).erase i.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ f hlast]; congr 1
  have hmap : (((Finset.univ : Finset (Fin (k + 2))).erase i.castSucc).erase (Fin.last (k + 1))) =
      ((Finset.univ : Finset (Fin (k + 1))).erase i).map
        ⟨Fin.castSucc, Fin.castSucc_injective (k + 1)⟩ := by
    ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hr_l, hr_i⟩ ↦ by
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hr_l
        exact ⟨j, fun hji ↦ hr_i (congrArg Fin.castSucc hji), rfl⟩,
      fun ⟨j, hji, hr⟩ ↦ hr ▸ ⟨(Fin.castSucc_lt_last j).ne, mt Fin.castSucc_inj.mp hji⟩⟩
  rw [hmap, Finset.prod_map]; rfl

private lemma prod_univ_erase_last {k : ℕ} (f : Fin (k + 2) → ℚ) :
    ∏ r ∈ (Finset.univ : Finset (Fin (k + 2))).erase (Fin.last (k + 1)), f r =
      ∏ r : Fin (k + 1), f r.castSucc := by
  have hmap : (Finset.univ : Finset (Fin (k + 2))).erase (Fin.last (k + 1)) =
      (Finset.univ : Finset (Fin (k + 1))).map ⟨Fin.castSucc, Fin.castSucc_injective (k + 1)⟩ := by
    ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hr ↦ by obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hr; exact ⟨j, trivial, rfl⟩,
      fun ⟨j, _, hj⟩ ↦ hj ▸ (Fin.castSucc_lt_last j).ne⟩
  rw [hmap, Finset.prod_map]; rfl

/-- **Truncation Boij–Söderberg Diamond Exchange**: if `x, y` of length `c ≥ 1` agree outside
`p.castSucc` with `x_p = a_p < b_p = y_p` and `x_c = y_c = a_c`, and `z, w` of length `c - 1`
truncate `a_c` from `x, y`, then `(a_c - b_p) π(y) + π(z) = (a_c - a_p) π(x) + π(w)`. -/
theorem diamond_exchange_trunc {c : ℕ} (hc : 1 ≤ c) {p : Fin c}
    {a_p b_p a_c : ℤ} (h₁ : a_p < b_p)
    {x y z w : DegreeSeq} (hx : x.len = c) (hy : y.len = c)
    (hz : z.len = c - 1) (hw : w.len = c - 1)
    (hagree_xy : ∀ i : Fin (c + 1), i ≠ p.castSucc → y.degAt hy i = x.degAt hx i)
    (hxp : x.degAt hx p.castSucc = a_p) (hyp : y.degAt hy p.castSucc = b_p)
    (hxc : x.degAt hx (Fin.last c) = a_c)
    (hz_trunc : ∀ i : Fin c, z.deg (i.cast (by omega)) = x.degAt hx i.castSucc)
    (hw_trunc : ∀ i : Fin c, w.deg (i.cast (by omega)) = y.degAt hy i.castSucc) :
    ((a_c - b_p : ℚ)) • pureDiagram y + pureDiagram z =
      ((a_c - a_p : ℚ)) • pureDiagram x + pureDiagram w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rcases x with ⟨⟨cx, dx⟩⟩; rcases y with ⟨⟨cy, dy⟩⟩
  rcases z with ⟨⟨cz, dz⟩⟩; rcases w with ⟨⟨cw, dw⟩⟩
  change cx = k + 1 at hx; change cy = k + 1 at hy; change cz = k at hz; change cw = k at hw
  subst cx cy cz cw
  simp only [← DegreeSeq.ofOrderEmbedding_def, DegreeSeq.degAt_ofOrderEmbedding,
    DegreeSeq.deg_ofOrderEmbedding] at *
  change ∀ i : Fin (k + 1), dz i = dx i.castSucc at hz_trunc
  change ∀ i : Fin (k + 1), dw i = dy i.castSucc at hw_trunc
  have hyc : dy (Fin.last (k + 1)) = a_c := by
    rw [hagree_xy _ (Fin.castSucc_lt_last p).ne.symm, hxc]
  have hbp_ac : b_p < a_c := hyp ▸ hyc ▸ dy.lt_iff_lt.mpr (Fin.castSucc_lt_last p)
  have hap_ac : a_p < a_c := h₁.trans hbp_ac
  ext ⟨m, a⟩
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  by_cases hm_neg : m < 0
  · have hno1 : ¬ (0 ≤ m ∧ m.toNat ≤ k + 1) := fun h ↦ not_lt_of_ge h.1 hm_neg
    have hno0 : ¬ (0 ≤ m ∧ m.toNat ≤ k) := fun h ↦ not_lt_of_ge h.1 hm_neg
    rw [coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding (k + 1) dy) hno1,
      coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding k dz) hno0,
      coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding (k + 1) dx) hno1,
      coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding k dw) hno0,
      mul_zero, mul_zero]
  · push Not at hm_neg
    by_cases hm_le_k : m.toNat ≤ k
    · let i : Fin (k + 1) := ⟨m.toNat, Nat.lt_succ_of_le hm_le_k⟩
      have hm_eq : m = (i : ℤ) := (Int.toNat_of_nonneg hm_neg).symm
      have hcs_eq : (i.castSucc : ℤ) = (i : ℤ) := by simp
      rw [hm_eq, coeff_pureDiagram_len_at dz i a, coeff_pureDiagram_len_at dw i a, ← hcs_eq,
        coeff_pureDiagram_len_at dy i.castSucc a, coeff_pureDiagram_len_at dx i.castSucc a]
      have hw_xz : pureDiagramWeight dx i.castSucc =
          (|(a_c : ℚ) - dx i.castSucc|)⁻¹ * pureDiagramWeight dz i := by
        rw [pureDiagramWeight, prod_univ_erase_castSucc i, hxc, pureDiagramWeight]
        exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by rw [hz_trunc r, hz_trunc i])
      have hw_yw : pureDiagramWeight dy i.castSucc =
          (|(a_c : ℚ) - dy i.castSucc|)⁻¹ * pureDiagramWeight dw i := by
        rw [pureDiagramWeight, prod_univ_erase_castSucc i, hyc, pureDiagramWeight]
        exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by rw [hw_trunc r, hw_trunc i])
      rw [hz_trunc i, hw_trunc i, hw_xz, hw_yw]
      by_cases hip : i = p
      · rw [hip, hyp, hxp]
        by_cases ha1 : a = a_p
        · subst a; simp only [ne_of_lt h₁, ↓reduceIte, mul_zero, zero_add, add_zero]
          exact (mul_abs_sub_inv_right hap_ac _).symm
        · by_cases ha2 : a = b_p
          · subst a; simp only [(ne_of_lt h₁).symm, ↓reduceIte, mul_zero, add_zero, zero_add]
            exact mul_abs_sub_inv_right hbp_ac _
          · simp [ha1, ha2]
      · have hip_cs : i.castSucc ≠ p.castSucc := mt Fin.castSucc_inj.mp hip
        rw [hagree_xy i.castSucc hip_cs]
        by_cases ha : a = dx i.castSucc
        · subst a; simp only [↓reduceIte]
          have hac_u : (0 : ℚ) < (a_c : ℚ) - dx i.castSucc :=
            sub_pos.mpr (by exact_mod_cast hxc ▸ dx.lt_iff_lt.mpr (Fin.castSucc_lt_last i))
          rw [abs_of_pos hac_u,
            pureDiagramWeight_eq_signed_inv_prod dz.strictMono i,
            pureDiagramWeight_eq_signed_inv_prod dw.strictMono i,
            hz_trunc i, hw_trunc i, hagree_xy i.castSucc hip_cs]
          have hp_m : p ∈ (Finset.univ : Finset (Fin (k + 1))).erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hip, Finset.mem_univ p⟩
          rw [← Finset.mul_prod_erase _ _ hp_m, ← Finset.mul_prod_erase _ _ hp_m,
            hz_trunc p, hw_trunc p, hxp, hyp]
          let T := ((Finset.univ : Finset (Fin (k + 1))).erase i).erase p
          have hT : (∏ r ∈ T, ((dx i.castSucc : ℚ) - dw r)) =
              ∏ r ∈ T, ((dx i.castSucc : ℚ) - dz r) :=
            Finset.prod_congr rfl fun r hr ↦ by
              rw [hw_trunc r, hz_trunc r,
                hagree_xy r.castSucc (mt Fin.castSucc_inj.mp (Finset.mem_erase.mp hr).1)]
          rw [hT]
          have hpf := diamond_pf_trunc (u := (dx i.castSucc : ℚ))
            (a_p := a_p) (b_p := b_p) (a_c := a_c) (ne_of_gt hac_u)
            (by rw [← hxp]; exact sub_ne_zero.mpr (by exact_mod_cast dx.injective.ne hip_cs))
            (by rw [← hagree_xy i.castSucc hip_cs, ← hyp];
                exact sub_ne_zero.mpr (by exact_mod_cast dy.injective.ne hip_cs))
          set prodT : ℚ := (∏ r ∈ T, ((dx i.castSucc : ℚ) - dz r))⁻¹
          simp only [mul_inv]
          calc
            (a_c - b_p : ℚ) * (((a_c : ℚ) - dx i.castSucc)⁻¹ *
                ((-1 : ℚ) ^ (k - i.1) * (((dx i.castSucc : ℚ) - b_p)⁻¹ * prodT))) +
              (-1 : ℚ) ^ (k - i.1) * (((dx i.castSucc : ℚ) - a_p)⁻¹ * prodT)
              = ((-1 : ℚ) ^ (k - i.1) * prodT) *
                  ((a_c - b_p : ℚ) * ((a_c : ℚ) - dx i.castSucc)⁻¹ *
                    ((dx i.castSucc : ℚ) - b_p)⁻¹ + ((dx i.castSucc : ℚ) - a_p)⁻¹) := by ring
            _ = ((-1 : ℚ) ^ (k - i.1) * prodT) *
                  ((a_c - a_p : ℚ) * ((a_c : ℚ) - dx i.castSucc)⁻¹ *
                    ((dx i.castSucc : ℚ) - a_p)⁻¹ + ((dx i.castSucc : ℚ) - b_p)⁻¹) := by rw [hpf]
            _ = (a_c - a_p : ℚ) * (((a_c : ℚ) - dx i.castSucc)⁻¹ *
                ((-1 : ℚ) ^ (k - i.1) * (((dx i.castSucc : ℚ) - a_p)⁻¹ * prodT))) +
              (-1 : ℚ) ^ (k - i.1) * (((dx i.castSucc : ℚ) - b_p)⁻¹ * prodT) := by ring
        · simp [ha]
    · by_cases hm_eq : m.toNat = k + 1
      · have hno0 : ¬ (0 ≤ m ∧ m.toNat ≤ k) := by omega
        have hm_last : m = ((Fin.last (k + 1) : Fin (k + 2)) : ℤ) := by
          have := Int.toNat_of_nonneg hm_neg; simp [Fin.last]; omega
        rw [coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding k dz) hno0,
          coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding k dw) hno0,
          add_zero, add_zero]
        rw [hm_last, coeff_pureDiagram_len_at dy, coeff_pureDiagram_len_at dx,
          hyc, hxc]
        by_cases ha : a = a_c
        · subst a; simp only [↓reduceIte]
          rw [pureDiagramWeight, pureDiagramWeight, prod_univ_erase_last, prod_univ_erase_last,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), hyp, hxp]
          have hrest :
              (∏ r ∈ (Finset.univ : Finset (Fin (k + 1))).erase p,
                  (|(dy r.castSucc : ℚ) - a_c|)⁻¹) =
                ∏ r ∈ (Finset.univ : Finset (Fin (k + 1))).erase p,
                  (|(dx r.castSucc : ℚ) - a_c|)⁻¹ :=
            Finset.prod_congr rfl fun r hr ↦ by
              rw [hagree_xy r.castSucc (mt Fin.castSucc_inj.mp (Finset.mem_erase.mp hr).1)]
          rw [hyc, hxc, hrest, mul_abs_sub_inv_left hbp_ac, mul_abs_sub_inv_left hap_ac]
        · simp [ha]
      · have hno1 : ¬ (0 ≤ m ∧ m.toNat ≤ k + 1) := by omega
        have hno0 : ¬ (0 ≤ m ∧ m.toNat ≤ k) := by omega
        rw [coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding (k + 1) dy) hno1,
          coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding k dz) hno0,
          coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding (k + 1) dx) hno1,
          coeff_pureDiagram_of_not_bounds (DegreeSeq.ofOrderEmbedding k dw) hno0,
          mul_zero, mul_zero]

end DiamondExchange

end TauCeti.Bigraded
