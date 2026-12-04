module

public import PaperLib.GroupTheory.Braid.SalvettiComplex

/-!
# Discrete Morse Matching Acyclicity and Block Decomposition for the Salvetti Complex

This module develops the general algebraic acyclicity and block-decomposition machinery for the
De Concini–Salvetti cochain complex `PaperLib.BraidGroup.SalvettiComplex` solely under standard
Lean axioms (zero `megatheorem`s):

- `PaperLib.BraidGroup.exact_of_matching`: universal discrete Morse matching acyclicity over any
  commutative ring `R`.
- `PaperLib.BraidGroup.salvettiCohomologyBlockEquiv`: direct-product block decomposition of
  `salvettiCohomology` along any finite coloring preserved by all nonzero-weight splits.
- `PaperLib.BraidGroup.blockAppendRestrictCohomology`: restriction isomorphism induced by
  appending an unsplittable trailing part `[E]` when the kernel subcomplex is exact.
- `PaperLib.BraidGroup.exact_of_lastIdx_matching`: parameterized last-index discrete Morse
  matching yielding acyclicity for both the odd-part matching (Arnol'd) and the minimum-bit
  matching (Fuks).

## References

- C. De Concini and M. Salvetti, "Cohomology of Artin groups", *Math. Res. Lett.* **3** (1996),
  no. 2, 293–297, Theorem 1 (DOI: `10.4310/MRL.1996.v3.n2.a13`).
- C. De Concini, C. Procesi, and M. Salvetti, "Arithmetic properties of the cohomology of braid
  groups", *Topology* **40** (2001), no. 4, 739–751, Section 1
  (DOI: `10.1016/S0040-9383(99)00081-6`).
-/

public section
universe u
namespace PaperLib.BraidGroup

/-! ### 1. Universal Discrete Morse Acyclicity and Block Decomposition -/

section Acyclicity

/-- If `f` vanishes on every nonzero-weight split of `c`, then `(salvettiDiff R n k f) c = 0`. -/
theorem salvettiDiff_eq_zero_of_splits_zero (R : Type u) [CommRing R] {n k : ℕ}
    {f : SalvettiCochain R n k} {c : SalvettiComp n (k + 1)}
    (h : ∀ (t : ℕ) (ht : t < c.1.length) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 → f (splitComp c t ht a ha1 ha2) = 0) :
    salvettiDiff R n k f c = 0 := by
  rw [salvettiDiff_apply_sum_range]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with ht
  · suffices hinner :
        (∑ a ∈ Finset.Ico 1 c.1[t],
          if ha : 1 ≤ a ∧ a < c.1[t] then
            (salvettiWeight a (c.1[t] - a) : R) * f (splitComp c t ht a ha.1 ha.2)
          else 0) = 0 by
      rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with ha
    · by_cases hw : (salvettiWeight a (c.1[t] - a) : R) = 0
      · rw [hw, zero_mul]
      · rw [h t ht a ha.1 ha.2 hw, mul_zero]
    · rfl
  · simp

/-- If `f` vanishes on all nonzero-weight splits of `c` other than `(t₀, a₀)`, then
`(salvettiDiff R n k f) c` reduces to that single term. -/
theorem salvettiDiff_eq_single_split (R : Type u) [CommRing R] {n k : ℕ}
    {f : SalvettiCochain R n k} {c : SalvettiComp n (k + 1)}
    (t₀ : ℕ) (ht₀ : t₀ < c.1.length) (a₀ : ℕ) (ha₀1 : 1 ≤ a₀) (ha₀2 : a₀ < c.1[t₀])
    (hother : ∀ (t : ℕ) (ht : t < c.1.length) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (t ≠ t₀ ∨ a ≠ a₀) → (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      f (splitComp c t ht a ha1 ha2) = 0) :
    salvettiDiff R n k f c =
      ((-1 : R) ^ t₀) * (salvettiWeight a₀ (c.1[t₀] - a₀) : R) *
        f (splitComp c t₀ ht₀ a₀ ha₀1 ha₀2) := by
  rw [salvettiDiff_apply_sum_range]
  rw [Finset.sum_eq_single t₀]
  · simp only [ht₀, ↓reduceDIte]
    rw [Finset.sum_eq_single a₀]
    · simp only [ha₀1, ha₀2, and_self, ↓reduceDIte, mul_assoc]
    · intro a _ hne
      split_ifs with ha
      · by_cases hw : (salvettiWeight a (c.1[t₀] - a) : R) = 0
        · rw [hw, zero_mul]
        · rw [hother t₀ ht₀ a ha.1 ha.2 (Or.inr hne) hw, mul_zero]
      · rfl
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Ico.mpr ⟨ha₀1, ha₀2⟩)
  · intro t _ hne
    split_ifs with ht
    · suffices hzero :
          (∑ a ∈ Finset.Ico 1 c.1[t],
            if ha : 1 ≤ a ∧ a < c.1[t] then
              (salvettiWeight a (c.1[t] - a) : R) * f (splitComp c t ht a ha.1 ha.2)
            else 0) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with ha
      · by_cases hw : (salvettiWeight a (c.1[t] - a) : R) = 0
        · rw [hw, zero_mul]
        · rw [hother t ht a ha.1 ha.2 (Or.inl hne) hw, mul_zero]
      · rfl
    · simp
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr ht₀)

/-- Universal discrete Morse matching acyclicity lemma for subcomplexes of the Salvetti cochain
complex over any commutative ring `R`. -/
theorem exact_of_matching (R : Type u) [CommRing R] (n B : ℕ)
    (S : ∀ k, SalvettiComp n k → Prop)
    (isTypeD : ∀ k, SalvettiComp n k → Prop)
    (level : ∀ k, SalvettiComp n k → ℕ)
    (up : ∀ k (c : SalvettiComp n k), S k c → isTypeD k c → SalvettiComp n (k + 1))
    (down : ∀ k (c : SalvettiComp n (k + 1)), S (k + 1) c → ¬ isTypeD (k + 1) c → SalvettiComp n k)
    (unitCoeff : ∀ k, SalvettiComp n k → Rˣ)
    (hup_S : ∀ k c hS hD, S (k + 1) (up k c hS hD))
    (hup_notD : ∀ k c hS hD, ¬ isTypeD (k + 1) (up k c hS hD))
    (hdown_S : ∀ k c hS hU, S k (down k c hS hU))
    (hdown_D : ∀ k c hS hU, isTypeD k (down k c hS hU))
    (hdown_up : ∀ k c hS hD, down k (up k c hS hD) (hup_S k c hS hD) (hup_notD k c hS hD) = c)
    (hup_down : ∀ k c hS hU, up k (down k c hS hU) (hdown_S k c hS hU) (hdown_D k c hS hU) = c)
    (hlevel_down : ∀ k c hS hU, level k (down k c hS hU) = level (k + 1) c)
    (hlevel_le : ∀ k c, S k c → level k c ≤ B)
    (hzero_noU : ∀ c : SalvettiComp n 0, S 0 c → isTypeD 0 c)
    (hS_closed : ∀ k (f : SalvettiCochain R n k), (∀ c, ¬ S k c → f c = 0) →
      ∀ c, ¬ S (k + 1) c → salvettiDiff R n k f c = 0)
    (hdiff_low : ∀ k (f : SalvettiCochain R n k) (L : ℕ),
      (∀ c, ¬ S k c → f c = 0) →
      (∀ c, S k c → level k c < L → f c = 0) →
      ∀ c, S (k + 1) c → level (k + 1) c < L → salvettiDiff R n k f c = 0)
    (hdiff_eq : ∀ k (f : SalvettiCochain R n k) (L : ℕ),
      (∀ c, ¬ S k c → f c = 0) →
      (∀ c, S k c → level k c < L → f c = 0) →
      (∀ c, S k c → level k c = L → ¬ isTypeD k c → f c = 0) →
      ∀ c (hS : S (k + 1) c) (hU : ¬ isTypeD (k + 1) c), level (k + 1) c = L →
        salvettiDiff R n k f c = (unitCoeff k (down k c hS hU) : R) * f (down k c hS hU)) :
    (∀ z : SalvettiCochain R n 0, (∀ c, ¬ S 0 c → z c = 0) →
      salvettiDiff R n 0 z = 0 → z = 0) ∧
    (∀ m (z : SalvettiCochain R n (m + 1)), (∀ c, ¬ S (m + 1) c → z c = 0) →
      salvettiDiff R n (m + 1) z = 0 →
      ∃ y : SalvettiCochain R n m, (∀ c, ¬ S m c → y c = 0) ∧ salvettiDiff R n m y = z) := by
  have hlevel_up : ∀ k c hS hD, level (k + 1) (up k c hS hD) = level k c := by
    intro k c hS hD
    have h := hlevel_down k (up k c hS hD) (hup_S k c hS hD) (hup_notD k c hS hD)
    rw [hdown_up] at h
    exact h.symm
  constructor
  · intro z hzS hdz
    have hind : ∀ L : ℕ, ∀ c, S 0 c → level 0 c < L → z c = 0 := by
      intro L
      induction L with
      | zero => intro c _ hlt; omega
      | succ L ih =>
        intro c hS hlt
        by_cases hltL : level 0 c < L
        · exact ih c hS hltL
        · have heq : level 0 c = L := by omega
          have hD : isTypeD 0 c := hzero_noU c hS
          let x := up 0 c hS hD
          have hxS : S 1 x := hup_S 0 c hS hD
          have hxU : ¬ isTypeD 1 x := hup_notD 0 c hS hD
          have hxL : level 1 x = L := (hlevel_up 0 c hS hD).trans heq
          have hdzx : salvettiDiff R n 0 z x = 0 := congrFun hdz x
          have hmul := hdiff_eq 0 z L hzS ih
            (fun c' hS' _ hU' ↦ (hU' (hzero_noU c' hS')).elim) x hxS hxU hxL
          rw [hdzx, hdown_up] at hmul
          have hmul_inv :=
            congrArg (fun v : R ↦ (((unitCoeff 0 c)⁻¹ : Rˣ) : R) * v) hmul.symm
          simpa [← mul_assoc] using hmul_inv
    funext c
    by_cases hS : S 0 c
    · exact hind (B + 1) c hS (Nat.lt_succ_of_le (hlevel_le 0 c hS))
    · exact hzS c hS
  · intro m z hzS hdz
    classical
    have hind : ∀ L : ℕ, ∃ y : SalvettiCochain R n m,
        (∀ c, ¬ S m c → y c = 0) ∧
        ∀ c, S (m + 1) c → level (m + 1) c < L → (z - salvettiDiff R n m y) c = 0 := by
      intro L
      induction L with
      | zero => exact ⟨0, fun _ _ ↦ rfl, fun _ _ hlt ↦ by omega⟩
      | succ L ih =>
        obtain ⟨y, hyS, hyL⟩ := ih
        let r : SalvettiCochain R n (m + 1) := z - salvettiDiff R n m y
        have hrS : ∀ c, ¬ S (m + 1) c → r c = 0 := by
          intro c hnot
          simp only [r, Pi.sub_apply, hzS c hnot, hS_closed m y hyS c hnot, sub_self]
        have hdr : salvettiDiff R n (m + 1) r = 0 := by
          simp only [r, map_sub, hdz, zero_sub, neg_eq_zero]
          exact LinearMap.congr_fun (salvettiDiff_comp_salvettiDiff R n m) y
        let δ : SalvettiCochain R n m := fun d ↦
          if h : S m d ∧ isTypeD m d ∧ level m d = L then
            (((unitCoeff m d)⁻¹ : Rˣ) : R) * r (up m d h.1 h.2.1)
          else 0
        have hδS : ∀ d, ¬ S m d → δ d = 0 := by
          intro d hnot
          simp [δ, hnot]
        have hδlow : ∀ d, S m d → level m d < L → δ d = 0 := by
          intro d _ hlt
          simp only [δ]
          split_ifs with h
          · omega
          · rfl
        have hδU : ∀ d, S m d → level m d = L → ¬ isTypeD m d → δ d = 0 := by
          intro d _ _ hU
          simp [δ, hU]
        let y' : SalvettiCochain R n m := y + δ
        let r' : SalvettiCochain R n (m + 1) := z - salvettiDiff R n m y'
        have hr'_eq : r' = r - salvettiDiff R n m δ := by
          simp only [r', y', r, map_add, sub_add_eq_sub_sub]
        have hy'S : ∀ d, ¬ S m d → y' d = 0 := by
          intro d hnot
          simp only [y', Pi.add_apply, hyS d hnot, hδS d hnot, add_zero]
        have hr'S : ∀ c, ¬ S (m + 1) c → r' c = 0 := by
          intro c hnot
          simp only [r', Pi.sub_apply, hzS c hnot, hS_closed m y' hy'S c hnot, sub_self]
        have hr'low : ∀ c, S (m + 1) c → level (m + 1) c < L → r' c = 0 := by
          intro c hS hlt
          have hrc : r c = 0 := hyL c hS hlt
          rw [hr'_eq, Pi.sub_apply, hrc, hdiff_low m δ L hδS hδlow c hS hlt, sub_self]
        have hr'U : ∀ c, S (m + 1) c → level (m + 1) c = L → ¬ isTypeD (m + 1) c → r' c = 0 := by
          intro c hS hlev hU
          rw [hr'_eq, Pi.sub_apply]
          have hdδ := hdiff_eq m δ L hδS hδlow hδU c hS hU hlev
          rw [hdδ]
          let d := down m c hS hU
          have hdS : S m d := hdown_S m c hS hU
          have hdD : isTypeD m d := hdown_D m c hS hU
          have hdL : level m d = L := (hlevel_down m c hS hU).trans hlev
          have hδd : δ d = (((unitCoeff m d)⁻¹ : Rˣ) : R) * r c := by
            simp only [δ, hdS, hdD, hdL, and_self, ↓reduceDIte, d, hup_down]
          rw [hδd, ← mul_assoc, Units.mul_inv, one_mul, sub_self]
        have hdr' : salvettiDiff R n (m + 1) r' = 0 := by
          rw [hr'_eq, map_sub, hdr, zero_sub, neg_eq_zero]
          exact LinearMap.congr_fun (salvettiDiff_comp_salvettiDiff R n m) δ
        refine ⟨y', hy'S, fun c hS hlt ↦ ?_⟩
        by_cases hltL : level (m + 1) c < L
        · exact hr'low c hS hltL
        · have heq : level (m + 1) c = L := by omega
          by_cases hD : isTypeD (m + 1) c
          · let x := up (m + 1) c hS hD
            have hxS : S (m + 2) x := hup_S (m + 1) c hS hD
            have hxU : ¬ isTypeD (m + 2) x := hup_notD (m + 1) c hS hD
            have hxL : level (m + 2) x = L := (hlevel_up (m + 1) c hS hD).trans heq
            have hdr'x : salvettiDiff R n (m + 1) r' x = 0 := congrFun hdr' x
            have hmul := hdiff_eq (m + 1) r' L hr'S hr'low hr'U x hxS hxU hxL
            rw [hdr'x, hdown_up] at hmul
            have hmul_inv :=
              congrArg (fun v : R ↦ (((unitCoeff (m + 1) c)⁻¹ : Rˣ) : R) * v) hmul.symm
            simpa [r', ← mul_assoc] using hmul_inv
          · exact hr'U c hS heq hD
    obtain ⟨y, hyS, hyall⟩ := hind (B + 1)
    refine ⟨y, hyS, ?_⟩
    funext c
    have hsub : (z - salvettiDiff R n m y) c = 0 := by
      by_cases hS : S (m + 1) c
      · exact hyall c hS (Nat.lt_succ_of_le (hlevel_le (m + 1) c hS))
      · simp only [Pi.sub_apply, hzS c hS, hS_closed m y hyS c hS, sub_self]
    exact (sub_eq_zero.mp hsub).symm

/-- Subcomplex of Salvetti cochains supported on compositions satisfying a predicate `P`. -/
abbrev BlockCochain (R : Type u) (n : ℕ) (P : ∀ k, SalvettiComp n k → Prop) (k : ℕ) : Type u :=
  { c : SalvettiComp n k // P k c } → R

/-- Zero-extension of a `P`-supported block cochain to a full Salvetti cochain. -/
def blockExtend (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)] (k : ℕ) :
    BlockCochain R n P k →ₗ[R] SalvettiCochain R n k where
  toFun g c := if h : P k c then g ⟨c, h⟩ else 0
  map_add' g₁ g₂ := funext fun c ↦ by by_cases h : P k c <;> simp [h]
  map_smul' r g := funext fun c ↦ by by_cases h : P k c <;> simp [h]

/-- Evaluation of `blockExtend` on a composition satisfying `P`. -/
@[simp]
theorem blockExtend_apply_of_mem {R : Type u} [CommRing R] {n : ℕ}
    {P : ∀ k, SalvettiComp n k → Prop} [∀ k, DecidablePred (P k)] {k : ℕ}
    (g : BlockCochain R n P k) {c : SalvettiComp n k} (hc : P k c) :
    blockExtend R n P k g c = g ⟨c, hc⟩ := by
  simp [blockExtend, hc]

/-- Restriction of a Salvetti cochain to compositions satisfying `P`. -/
def blockRestrict (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) (k : ℕ) :
    SalvettiCochain R n k →ₗ[R] BlockCochain R n P k where
  toFun f c := f c.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `blockRestrict` on a composition satisfying `P`. -/
@[simp]
theorem blockRestrict_apply {R : Type u} [CommRing R] {n : ℕ}
    {P : ∀ k, SalvettiComp n k → Prop} {k : ℕ}
    (f : SalvettiCochain R n k) (c : { c : SalvettiComp n k // P k c }) :
    blockRestrict R n P k f c = f c.1 := by rfl

/-- Salvetti coboundary restricted to the `P`-block. -/
def blockDiff (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)] (k : ℕ) :
    BlockCochain R n P k →ₗ[R] BlockCochain R n P (k + 1) :=
  (blockRestrict R n P (k + 1)).comp ((salvettiDiff R n k).comp (blockExtend R n P k))

/-- Evaluation of `blockDiff` in terms of `salvettiDiff` and `blockExtend`. -/
@[simp]
theorem blockDiff_apply {R : Type u} [CommRing R] {n : ℕ}
    {P : ∀ k, SalvettiComp n k → Prop} [∀ k, DecidablePred (P k)] {k : ℕ}
    (g : BlockCochain R n P k) (c : { c : SalvettiComp n (k + 1) // P (k + 1) c }) :
    blockDiff R n P k g c = salvettiDiff R n k (blockExtend R n P k g) c.1 := by
  rfl

/-- Degree-`k` cocycles of the `P`-block subcomplex. -/
abbrev blockZ (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)] (k : ℕ) :
    Submodule R (BlockCochain R n P k) :=
  LinearMap.ker (blockDiff R n P k)

/-- Degree-`k` coboundaries of the `P`-block subcomplex. -/
def blockB (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)] :
    ∀ k, Submodule R (BlockCochain R n P k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (blockDiff R n P k)

/-- Degree-`k` cohomology of the `P`-block subcomplex. -/
abbrev blockCohomology (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)] (k : ℕ) : Type u :=
  blockZ R n P k ⧸ (blockB R n P k).comap (blockZ R n P k).subtype

/-- If `P` is preserved by nonzero-weight splits, `blockRestrict` intertwines `salvettiDiff` and
`blockDiff`. -/
theorem blockDiff_comp_blockRestrict (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)]
    (hP : ∀ k (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ)
      (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P k (splitComp c t ht a ha1 ha2) ↔ P (k + 1) c))
    (k : ℕ) (f : SalvettiCochain R n k) :
    blockDiff R n P k (blockRestrict R n P k f) =
      blockRestrict R n P (k + 1) (salvettiDiff R n k f) := by
  funext c
  change salvettiDiff R n k (blockExtend R n P k (blockRestrict R n P k f)) c.1 =
    salvettiDiff R n k f c.1
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  refine salvettiDiff_eq_zero_of_splits_zero R fun t ht a ha1 ha2 hw ↦ ?_
  have hs : P k (splitComp c.1 t ht a ha1 ha2) := (hP k c.1 t ht a ha1 ha2 hw).mpr c.2
  simp [blockExtend, blockRestrict, hs]

/-- If `P` is preserved by nonzero-weight splits, `blockExtend` intertwines `blockDiff` and
`salvettiDiff`. -/
theorem salvettiDiff_blockExtend (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)]
    (hP : ∀ k (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ)
      (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P k (splitComp c t ht a ha1 ha2) ↔ P (k + 1) c))
    (k : ℕ) (g : BlockCochain R n P k) :
    salvettiDiff R n k (blockExtend R n P k g) =
      blockExtend R n P (k + 1) (blockDiff R n P k g) := by
  funext c
  by_cases hc : P (k + 1) c
  · simp [blockExtend, blockDiff, blockRestrict, hc]
  · simp only [blockExtend, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceDIte]
    refine salvettiDiff_eq_zero_of_splits_zero R fun t ht a ha1 ha2 hw ↦ ?_
    have hs : ¬ P k (splitComp c t ht a ha1 ha2) :=
      fun h ↦ hc ((hP k c t ht a ha1 ha2 hw).mp h)
    simp [hs]

/-- Block decomposition of Salvetti cohomology along any finite coloring preserved by all
nonzero-weight splits. -/
noncomputable def salvettiCohomologyBlockEquiv (R : Type u) [CommRing R] (n : ℕ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (col : ∀ k, SalvettiComp n k → ι)
    (hcol_mem : ∀ k c, col k c ∈ s)
    (hcol_split : ∀ k (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ)
      (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      col k (splitComp c t ht a ha1 ha2) = col (k + 1) c) (k : ℕ) :
    salvettiCohomology R n k ≃ₗ[R]
      ∀ i : s, blockCohomology R n (fun j c ↦ col j c = i.1) k := by
  have hP : ∀ i : s, ∀ j (c : SalvettiComp n (j + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ)
      (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (col j (splitComp c t ht a ha1 ha2) = i.1 ↔ col (j + 1) c = i.1) := by
    intro i j c t ht a ha1 ha2 hw
    rw [hcol_split j c t ht a ha1 ha2 hw]
  let P (i : s) (j : ℕ) (c : SalvettiComp n j) : Prop := col j c = i.1
  let toZ : salvettiZ R n k →ₗ[R] ∀ i : s, blockZ R n (P i) k :=
    { toFun := fun z i ↦ ⟨blockRestrict R n (P i) k z.1, by
        rw [LinearMap.mem_ker, blockDiff_comp_blockRestrict R n (P i) (hP i),
          LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ofZ : (∀ i : s, blockZ R n (P i) k) →ₗ[R] salvettiZ R n k :=
    { toFun := fun z ↦ ⟨∑ i : s, blockExtend R n (P i) k (z i).1, by
        rw [LinearMap.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [salvettiDiff_blockExtend R n (P i) (hP i), LinearMap.mem_ker.mp (z i).2, map_zero]⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun r z ↦ Subtype.ext (by simp [Finset.smul_sum]) }
  have hsum_ext : ∀ j (f : SalvettiCochain R n j),
      (∑ i : s, blockExtend R n (P i) j (blockRestrict R n (P i) j f)) = f := by
    intro j f
    funext c
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨col j c, hcol_mem j c⟩]
    · simp [blockExtend, blockRestrict, P]
    · intro i _ hne
      have hne' : col j c ≠ i.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [blockExtend, P, hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hrest_ext : ∀ j (i₀ : s) (g : ∀ i : s, BlockCochain R n (P i) j),
      blockRestrict R n (P i₀) j (∑ i : s, blockExtend R n (P i) j (g i)) = g i₀ := by
    intro j i₀ g
    funext c
    simp only [blockRestrict, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [blockExtend, c.2]
    · intro i _ hne
      have hne' : col j c.1 ≠ i.1 := by rw [c.2]; exact fun h ↦ hne (Subtype.ext h.symm)
      simp [blockExtend, P, hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have htoB : ∀ z : salvettiZ R n k, z ∈ (salvettiB R n k).comap (salvettiZ R n k).subtype →
      ∀ i : s, toZ z i ∈ (blockB R n (P i) k).comap (blockZ R n (P i) k).subtype := by
    intro z hz i
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
    cases k with
    | zero =>
      rw [salvettiB_zero] at hz
      simp only [Submodule.mem_bot] at hz
      simp only [blockB, Submodule.mem_bot]
      change blockRestrict R n (P i) 0 z.1 = 0
      rw [hz, map_zero]
    | succ m =>
      rw [salvettiB_succ] at hz
      obtain ⟨y, hy⟩ := hz
      refine ⟨blockRestrict R n (P i) m y, ?_⟩
      rw [blockDiff_comp_blockRestrict R n (P i) (hP i), hy]; rfl
  have hofB : ∀ z : ∀ i : s, blockZ R n (P i) k,
      (∀ i : s, z i ∈ (blockB R n (P i) k).comap (blockZ R n (P i) k).subtype) →
      ofZ z ∈ (salvettiB R n k).comap (salvettiZ R n k).subtype := by
    intro z hz
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
    cases k with
    | zero =>
      rw [salvettiB_zero]
      simp only [Submodule.mem_bot, ofZ, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := hz i
      simp only [blockB, Submodule.mem_bot] at hi
      rw [hi, map_zero]
    | succ m =>
      rw [salvettiB_succ]
      have hex : ∀ i : s, ∃ y : BlockCochain R n (P i) m, blockDiff R n (P i) m y = (z i).1 :=
        fun i ↦ hz i
      choose ys hys using hex
      refine ⟨∑ i : s, blockExtend R n (P i) m (ys i), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [salvettiDiff_blockExtend R n (P i) (hP i), hys i]
  have hout_eq : ∀ (i : s) (x : blockCohomology R n (P i) k),
      Submodule.Quotient.mk (Quotient.out x) = x :=
    fun _ x ↦ Quotient.out_eq x
  let fwd : salvettiCohomology R n k →ₗ[R] ∀ i : s, blockCohomology R n (P i) k :=
    Submodule.liftQ _
      (LinearMap.pi fun i ↦ (Submodule.mkQ _).comp ((LinearMap.proj i).comp toZ))
      (fun z hz ↦ by
        rw [LinearMap.mem_ker]
        funext i
        simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact htoB z hz i)
  let bwd : (∀ i : s, blockCohomology R n (P i) k) →ₗ[R] salvettiCohomology R n k :=
    { toFun := fun q ↦ Submodule.Quotient.mk (ofZ fun i ↦ Quotient.out (q i))
      map_add' := fun q₁ q₂ ↦ by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        rw [← map_add, ← map_sub]
        refine hofB _ fun i ↦ ?_
        change Quotient.out (q₁ i + q₂ i) - (Quotient.out (q₁ i) + Quotient.out (q₂ i)) ∈ _
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_add, hout_eq, hout_eq, hout_eq]
      map_smul' := fun r q ↦ by
        simp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← map_smul, ← map_sub]
        refine hofB _ fun i ↦ ?_
        change Quotient.out ((r • q) i) - r • Quotient.out (q i) ∈ _
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul, Pi.smul_apply, hout_eq,
          hout_eq] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun q ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, fwd, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.liftQ_apply, LinearMap.pi_apply, LinearMap.proj_apply, Submodule.mkQ_apply]
    have hEq : toZ (ofZ fun j ↦ Quotient.out (q j)) i = Quotient.out (q i) :=
      Subtype.ext (hrest_ext k i fun j ↦ (Quotient.out (q j)).1)
    rw [hEq, hout_eq]
  · refine LinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with | _ z =>
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, Submodule.liftQ_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.proj_apply,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have hof_to : ofZ (toZ z) = z := Subtype.ext (hsum_ext k z.1)
    let qz : ∀ i, blockZ R n (P i) k := fun i ↦
      Quotient.out (Submodule.Quotient.mk
        (p := (blockB R n (P i) k).comap (blockZ R n (P i) k).subtype) (toZ z i))
    have hsub : ofZ qz - z = ofZ (qz - toZ z) := by rw [map_sub, hof_to]
    rw [hsub]
    refine hofB _ fun i ↦ ?_
    rw [Pi.sub_apply, ← Submodule.Quotient.eq, hout_eq]

/-- Explicit evaluation of `salvettiCohomologyBlockEquiv` on a cocycle class. -/
theorem salvettiCohomologyBlockEquiv_mk (R : Type u) [CommRing R] (n : ℕ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (col : ∀ k, SalvettiComp n k → ι)
    (hcol_mem : ∀ k c, col k c ∈ s)
    (hcol_split : ∀ k (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ)
      (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      col k (splitComp c t ht a ha1 ha2) = col (k + 1) c) (k : ℕ)
    (z : salvettiZ R n k) (i : s) :
    salvettiCohomologyBlockEquiv R n s col hcol_mem hcol_split k (Submodule.Quotient.mk z) i =
      Submodule.Quotient.mk
        ⟨blockRestrict R n (fun j c ↦ col j c = i.1) k z.1, by
          rw [LinearMap.mem_ker, blockDiff_comp_blockRestrict R n _
            (fun j c t ht a ha1 ha2 hw ↦ by rw [hcol_split j c t ht a ha1 ha2 hw]),
            LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  rfl

/-- If every `P`-supported cocycle is a `P`-supported coboundary, then `blockCohomology` is
subsingleton. -/
theorem subsingleton_blockCohomology_of_exact (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop) [∀ k, DecidablePred (P k)]
    (hP : ∀ k (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ)
      (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P k (splitComp c t ht a ha1 ha2) ↔ P (k + 1) c))
    (k : ℕ)
    (hexact : ∀ z : SalvettiCochain R n k, (∀ c, ¬ P k c → z c = 0) →
      salvettiDiff R n k z = 0 →
      match k with
      | 0 => z = 0
      | m + 1 => ∃ y : SalvettiCochain R n m,
          (∀ c, ¬ P m c → y c = 0) ∧ salvettiDiff R n m y = z) :
    Subsingleton (blockCohomology R n P k) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro z _
  simp only [Submodule.mem_comap, Submodule.coe_subtype]
  let zE : SalvettiCochain R n k := blockExtend R n P k z.1
  have hzES : ∀ c, ¬ P k c → zE c = 0 := fun c hc ↦ by simp [zE, blockExtend, hc]
  have hdzE : salvettiDiff R n k zE = 0 := by
    rw [salvettiDiff_blockExtend R n P hP, LinearMap.mem_ker.mp z.2, map_zero]
  have hres := hexact zE hzES hdzE
  cases k with
  | zero =>
    simp only [blockB, Submodule.mem_bot]
    funext c
    have hc := congrFun hres c.1
    simpa [zE, blockExtend, c.2] using hc
  | succ m =>
    obtain ⟨y, _, hy⟩ := hres
    refine ⟨blockRestrict R n P m y, ?_⟩
    funext c
    have h1 := congrFun (blockDiff_comp_blockRestrict R n P hP m y) c
    rw [h1]
    change salvettiDiff R n m y c.1 = z.1 c
    rw [hy]
    simp [zE, blockExtend, c.2]


private theorem mem_blockB_of_exact {R : Type u} [CommRing R] {n E : ℕ}
    {P : ∀ k, SalvettiComp n k → Prop} [∀ k, DecidablePred (P k)]
    (hP : ∀ j (c : SalvettiComp n (j + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P j (splitComp c t ht a ha1 ha2) ↔ P (j + 1) c))
    (hker_exact :
      (∀ z : SalvettiCochain R n 0,
        (∀ c, ¬ (P 0 c ∧ c.1.getLast? ≠ some E) → z c = 0) →
        salvettiDiff R n 0 z = 0 → z = 0) ∧
      (∀ m (z : SalvettiCochain R n (m + 1)),
        (∀ c, ¬ (P (m + 1) c ∧ c.1.getLast? ≠ some E) → z c = 0) →
        salvettiDiff R n (m + 1) z = 0 →
        ∃ y : SalvettiCochain R n m,
          (∀ c, ¬ (P m c ∧ c.1.getLast? ≠ some E) → y c = 0) ∧ salvettiDiff R n m y = z))
    {d : ℕ} (f : BlockCochain R n P d)
    (hvan : ∀ c, ¬ (P d c ∧ c.1.getLast? ≠ some E) → blockExtend R n P d f c = 0)
    (hdf : blockDiff R n P d f = 0) :
    f ∈ blockB R n P d := by
  have hdzE : salvettiDiff R n d (blockExtend R n P d f) = 0 := by
    rw [salvettiDiff_blockExtend R n P hP, hdf, map_zero]
  cases d with
  | zero =>
    have h0 := hker_exact.1 (blockExtend R n P 0 f) hvan hdzE
    simp only [blockB, Submodule.mem_bot]
    funext c
    have hc := congrFun h0 c.1
    simpa [blockExtend, c.2] using hc
  | succ r =>
    obtain ⟨y, _, hy⟩ := hker_exact.2 r (blockExtend R n P (r + 1) f) hvan hdzE
    refine ⟨blockRestrict R n P r y, funext fun c ↦ ?_⟩
    rw [congrFun (blockDiff_comp_blockRestrict R n P hP r y) c]
    change salvettiDiff R n r y c.1 = f c
    rw [hy]; simp [blockExtend, c.2]

private theorem rest_zero_eq_zero_of_mem_blockB {R : Type u} [CommRing R] {n₁ n₂ E : ℕ}
    (hE_pos : 1 ≤ E) (hn : n₂ = n₁ + E)
    (P₂ : ∀ k, SalvettiComp n₂ k → Prop) [∀ k, DecidablePred (P₂ k)]
    (hE_nonsplit : ∀ a, 1 ≤ a → a < E → (salvettiWeight a (E - a) : R) = 0)
    {d : ℕ} (hd : d = E - 1) (f : BlockCochain R n₂ P₂ d) (hf : f ∈ blockB R n₂ P₂ d)
    (c : SalvettiComp n₁ 0)
    (hc : P₂ d ⟨c.1 ++ [E], by
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact c.2.1 a ha
      · exact hE_pos,
      by simp [c.2.2.1, hn],
      by simp only [List.length_append, List.length_cons, List.length_nil]
         have := c.2.2.2; omega⟩) :
    f ⟨⟨c.1 ++ [E], by
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact c.2.1 a ha
      · exact hE_pos,
      by simp [c.2.2.1, hn],
      by simp only [List.length_append, List.length_cons, List.length_nil]
         have := c.2.2.2; omega⟩, hc⟩ = 0 := by
  cases d with
  | zero =>
    simp only [blockB, Submodule.mem_bot] at hf
    rw [hf]; rfl
  | succ r =>
    obtain ⟨y, hy⟩ := hf
    rw [← hy]
    change salvettiDiff R n₂ r (blockExtend R n₂ P₂ r y) _ = 0
    refine salvettiDiff_eq_zero_of_splits_zero R fun t ht a ha1 ha2 hw ↦ ?_
    have hall1 := mem_salvettiComp_zero_eq_one c
    by_cases ht' : t < c.1.length
    · have h1 : (c.1 ++ [E])[t]'ht = c.1[t]'ht' := List.getElem_append_left ht'
      have hEq1 : c.1[t]'ht' = 1 := hall1 _ (List.getElem_mem ht')
      change a < (c.1 ++ [E])[t]'ht at ha2
      rw [h1, hEq1] at ha2; omega
    · have htl : t = c.1.length := by
        change t < (c.1 ++ [E]).length at ht
        simp only [List.length_append, List.length_singleton] at ht; omega
      have hEqE : (c.1 ++ [E])[t]'ht = E := by subst htl; simp
      change a < (c.1 ++ [E])[t]'ht at ha2
      change (salvettiWeight a ((c.1 ++ [E])[t]'ht - a) : R) ≠ 0 at hw
      rw [hEqE] at ha2 hw
      exact (hw (hE_nonsplit a ha1 ha2)).elim

/-- General cochain restriction isomorphism for appending an unsplittable trailing part `[E]` on a
split-closed block `P`. -/
noncomputable def blockAppendRestrictCohomology (R : Type u) [CommRing R]
    {n₁ n₂ E : ℕ} (hE_pos : 1 ≤ E) (hn : n₂ = n₁ + E)
    (P₁ : ∀ k, SalvettiComp n₁ k → Prop) [∀ k, DecidablePred (P₁ k)]
    (P₂ : ∀ k, SalvettiComp n₂ k → Prop) [∀ k, DecidablePred (P₂ k)]
    (hP₂ : ∀ k (c : SalvettiComp n₂ (k + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P₂ k (splitComp c t ht a ha1 ha2) ↔ P₂ (k + 1) c))
    (hE_nonsplit : ∀ a, 1 ≤ a → a < E → (salvettiWeight a (E - a) : R) = 0)
    (hP_append : ∀ k (c : SalvettiComp n₁ k),
      P₁ k c ↔ P₂ ((E - 1) + k) ⟨c.1 ++ [E], by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact c.2.1 a ha
        · exact (List.mem_singleton.mp ha) ▸ hE_pos,
        by simp [c.2.2.1, hn],
        by simp only [List.length_append, List.length_cons, List.length_nil]
           have := c.2.2.2; omega⟩)
    (hker_exact :
      (∀ z : SalvettiCochain R n₂ 0,
        (∀ c, ¬ (P₂ 0 c ∧ c.1.getLast? ≠ some E) → z c = 0) →
        salvettiDiff R n₂ 0 z = 0 → z = 0) ∧
      (∀ m (z : SalvettiCochain R n₂ (m + 1)),
        (∀ c, ¬ (P₂ (m + 1) c ∧ c.1.getLast? ≠ some E) → z c = 0) →
        salvettiDiff R n₂ (m + 1) z = 0 →
        ∃ y : SalvettiCochain R n₂ m,
          (∀ c, ¬ (P₂ m c ∧ c.1.getLast? ≠ some E) → y c = 0) ∧
            salvettiDiff R n₂ m y = z))
    (k : ℕ) :
    blockCohomology R n₂ P₂ ((E - 1) + k) ≃ₗ[R] blockCohomology R n₁ P₁ k := by
  let appComp (j : ℕ) (c : SalvettiComp n₁ j) : SalvettiComp n₂ ((E - 1) + j) :=
    ⟨c.1 ++ [E], by
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact c.2.1 a ha
      · exact hE_pos,
      by simp [c.2.2.1, hn],
      by simp only [List.length_append, List.length_cons, List.length_nil]
         have := c.2.2.2; omega⟩
  let rest (j : ℕ) :
      BlockCochain R n₂ P₂ ((E - 1) + j) →ₗ[R] BlockCochain R n₁ P₁ j :=
    { toFun := fun f c ↦ f ⟨appComp j c.1, (hP_append j c.1).mp c.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomm : ∀ j (f : BlockCochain R n₂ P₂ ((E - 1) + j)),
      rest (j + 1) (blockDiff R n₂ P₂ ((E - 1) + j) f) = blockDiff R n₁ P₁ j (rest j f) := by
    intro j f
    funext c
    change salvettiDiff R n₂ ((E - 1) + j) (blockExtend R n₂ P₂ ((E - 1) + j) f)
        (appComp (j + 1) c.1) =
      salvettiDiff R n₁ j (blockExtend R n₁ P₁ j (rest j f)) c.1
    rw [salvettiDiff_apply_sum_range, salvettiDiff_apply_sum_range]
    have hrange : Finset.range (appComp (j + 1) c.1).1.length =
        Finset.range (c.1.1.length + 1) := by
      simp [appComp]
    rw [hrange, Finset.sum_range_succ]
    have hlast : (if ht : c.1.1.length < (appComp (j + 1) c.1).1.length then
        ∑ a ∈ Finset.Ico 1 ((appComp (j + 1) c.1).1[c.1.1.length]'ht),
          if ha : 1 ≤ a ∧ a < (appComp (j + 1) c.1).1[c.1.1.length]'ht then
            (salvettiWeight a ((appComp (j + 1) c.1).1[c.1.1.length]'ht - a) : R) *
              blockExtend R n₂ P₂ ((E - 1) + j) f
                (splitComp (appComp (j + 1) c.1) c.1.1.length ht a ha.1 ha.2)
          else 0
        else 0) = 0 := by
      have hlt : c.1.1.length < (appComp (j + 1) c.1).1.length := by simp [appComp]
      have hget : (appComp (j + 1) c.1).1[c.1.1.length]'hlt = E := by simp [appComp]
      simp only [hlt, ↓reduceDIte, hget]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with ha
      · rw [hE_nonsplit a ha.1 ha.2, zero_mul]
      · rfl
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt : t < c.1.1.length := Finset.mem_range.mp ht
    have hlt' : t < (appComp (j + 1) c.1).1.length := by simp [appComp]; omega
    have hget : (appComp (j + 1) c.1).1[t]'hlt' = c.1.1[t]'hlt := List.getElem_append_left hlt
    simp only [hlt, hlt', ↓reduceDIte, hget]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · have ha2' : a < (appComp (j + 1) c.1).1[t]'hlt' := by rw [hget]; exact ha.2
      have hsp : splitComp (appComp (j + 1) c.1) t hlt' a ha.1 ha2' =
          appComp j (splitComp c.1 t hlt a ha.1 ha.2) :=
        Subtype.ext (by simp only [coe_splitComp, appComp]; exact splitList_append_singleton hlt)
      rw [hsp]
      by_cases hp : P₁ j (splitComp c.1 t hlt a ha.1 ha.2)
      · have hp2 : P₂ ((E - 1) + j) (appComp j (splitComp c.1 t hlt a ha.1 ha.2)) :=
          (hP_append j _).mp hp
        simp [blockExtend, rest, hp, hp2]
      · have hp2 : ¬ P₂ ((E - 1) + j) (appComp j (splitComp c.1 t hlt a ha.1 ha.2)) :=
          fun h ↦ hp ((hP_append j _).mpr h)
        simp [blockExtend, hp, hp2]
    · rfl
  have hsurj_cochain : ∀ j, Function.Surjective (rest j) := by
    intro j g
    classical
    refine ⟨fun c ↦
      if h : ∃ c' : { x : SalvettiComp n₁ j // P₁ j x }, appComp j c'.1 = c.1 then
        g h.choose
      else 0, funext fun c ↦ ?_⟩
    have hex : ∃ c' : { x : SalvettiComp n₁ j // P₁ j x }, appComp j c'.1 = appComp j c.1 :=
      ⟨c, rfl⟩
    simp only [rest, LinearMap.coe_mk, AddHom.coe_mk, hex, ↓reduceDIte]
    have hinj : hex.choose = c := by
      apply Subtype.ext; apply Subtype.ext
      have hval := congrArg (fun x : SalvettiComp n₂ ((E - 1) + j) ↦ x.1) hex.choose_spec
      simp only [appComp, List.append_cancel_right_eq] at hval
      exact hval
    rw [hinj]
  have hker_vanish : ∀ j (f : BlockCochain R n₂ P₂ ((E - 1) + j)),
      rest j f = 0 →
      ∀ c, ¬ (P₂ ((E - 1) + j) c ∧ c.1.getLast? ≠ some E) →
        blockExtend R n₂ P₂ ((E - 1) + j) f c = 0 := by
    intro j f hf c hnot
    by_cases hp : P₂ ((E - 1) + j) c
    · have hlast : c.1.getLast? = some E := by
        by_contra hne; exact hnot ⟨hp, hne⟩
      have hne_nil : c.1 ≠ [] := by intro h; simp [h] at hlast
      let pref := c.1.dropLast
      have hcat : pref ++ [E] = c.1 := by
        have h1 := List.dropLast_append_getLast hne_nil
        have h2 : c.1.getLast hne_nil = E := by
          rw [List.getLast?_eq_getLast_of_ne_nil hne_nil] at hlast
          exact Option.some.inj hlast
        rw [h2] at h1
        exact h1
      let c' : SalvettiComp n₁ j := ⟨pref, by
        intro a ha
        have hmem : a ∈ c.1 := by rw [← hcat]; simp [ha]
        exact c.2.1 a hmem, by
        have hsum := c.2.2.1
        rw [← hcat, List.sum_append, List.sum_singleton] at hsum
        omega, by
        have hlen := c.2.2.2
        rw [← hcat, List.length_append, List.length_singleton] at hlen
        omega⟩
      have happ : appComp j c' = c := Subtype.ext hcat
      have hp1 : P₁ j c' := (hP_append j c').mpr (by
        change P₂ ((E - 1) + j) (appComp j c'); rw [happ]; exact hp)
      have hfc := congrFun hf ⟨c', hp1⟩
      simp only [blockExtend, LinearMap.coe_mk, AddHom.coe_mk, hp, ↓reduceDIte]
      have hsub : (⟨c, hp⟩ : { x // P₂ ((E - 1) + j) x }) =
          ⟨appComp j c', (hP_append j c').mp hp1⟩ :=
        Subtype.ext happ.symm
      rw [hsub]
      exact hfc
    · simp [blockExtend, hp]
  have hdd_block : ∀ m (f : BlockCochain R n₂ P₂ m),
      blockDiff R n₂ P₂ (m + 1) (blockDiff R n₂ P₂ m f) = 0 := by
    intro m f
    funext c
    have h1 := congrFun (blockDiff_comp_blockRestrict R n₂ P₂ hP₂ (m + 1)
      (salvettiDiff R n₂ m (blockExtend R n₂ P₂ m f))) c
    change blockDiff R n₂ P₂ (m + 1) (blockRestrict R n₂ P₂ (m + 1)
      (salvettiDiff R n₂ m (blockExtend R n₂ P₂ m f))) c = 0
    rw [h1]
    exact congrFun (LinearMap.congr_fun (salvettiDiff_comp_salvettiDiff R n₂ m) _) c.1
  let toH : blockCohomology R n₂ P₂ ((E - 1) + k) →ₗ[R] blockCohomology R n₁ P₁ k :=
    Submodule.mapQ _ _
      ((rest k).restrict fun f hf ↦ by
        rw [LinearMap.mem_ker] at hf ⊢
        rw [← hcomm k f, hf, map_zero])
      (by
        intro z hz
        simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
        cases k with
        | zero =>
          simp only [blockB, Submodule.mem_bot]
          funext c
          exact rest_zero_eq_zero_of_mem_blockB hE_pos hn P₂ hE_nonsplit rfl z.1 hz c.1
            ((hP_append 0 c.1).mp c.2)
        | succ m =>
          obtain ⟨y, hy⟩ := hz
          change blockDiff R n₂ P₂ ((E - 1) + m) y = z.1 at hy
          refine ⟨rest m y, ?_⟩
          rw [← hcomm m y, hy]; rfl)
  have hbij : Function.Bijective toH := by
    constructor
    · intro x₁ x₂ hx
      induction x₁ using Submodule.Quotient.induction_on with | _ z₁ =>
      induction x₂ using Submodule.Quotient.induction_on with | _ z₂ =>
      rw [← sub_eq_zero] at hx ⊢
      rw [← map_sub] at hx
      rw [← Submodule.Quotient.mk_sub] at hx ⊢
      change Submodule.Quotient.mk (⟨rest k (z₁ - z₂).1, _⟩ : blockZ R n₁ P₁ k) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      change rest k (z₁ - z₂).1 ∈ blockB R n₁ P₁ k at hx
      cases k with
      | zero =>
        simp only [blockB, Submodule.mem_bot] at hx
        exact mem_blockB_of_exact hP₂ hker_exact (z₁ - z₂).1 (hker_vanish 0 (z₁ - z₂).1 hx)
          (LinearMap.mem_ker.mp (z₁ - z₂).2)
      | succ m =>
        obtain ⟨y₀, hy₀⟩ := hx
        obtain ⟨y, hy⟩ := hsurj_cochain m y₀
        let w : BlockCochain R n₂ P₂ ((E - 1) + (m + 1)) :=
          (z₁ - z₂).1 - blockDiff R n₂ P₂ ((E - 1) + m) y
        have hw_rest : rest (m + 1) w = 0 := by
          simp only [w, map_sub, hcomm m y, hy, hy₀, sub_self]
        let wE := blockExtend R n₂ P₂ ((E - 1) + (m + 1)) w
        have hwES : ∀ c, ¬ (P₂ ((E - 1) + (m + 1)) c ∧ c.1.getLast? ≠ some E) → wE c = 0 :=
          hker_vanish (m + 1) w hw_rest
        have hdwE : salvettiDiff R n₂ ((E - 1) + (m + 1)) wE = 0 := by
          rw [salvettiDiff_blockExtend R n₂ P₂ hP₂]
          have hdd : blockDiff R n₂ P₂ ((E - 1) + (m + 1))
              (blockDiff R n₂ P₂ ((E - 1) + m) y) = 0 :=
            hdd_block ((E - 1) + m) y
          have hdw : blockDiff R n₂ P₂ ((E - 1) + (m + 1)) w = 0 := by
            dsimp only [w]
            rw [map_sub, LinearMap.mem_ker.mp (z₁ - z₂).2, hdd, sub_self]
          rw [hdw, map_zero]
        obtain ⟨u, _, hu⟩ := hker_exact.2 ((E - 1) + m) wE hwES hdwE
        refine ⟨y + blockRestrict R n₂ P₂ ((E - 1) + m) u, ?_⟩
        funext c
        rw [map_add, Pi.add_apply]
        change blockDiff R n₂ P₂ ((E - 1) + m) y c +
            blockDiff R n₂ P₂ ((E - 1) + m) (blockRestrict R n₂ P₂ ((E - 1) + m) u) c =
          (z₁ - z₂).1 c
        rw [congrFun (blockDiff_comp_blockRestrict R n₂ P₂ hP₂ ((E - 1) + m) u) c]
        change blockDiff R n₂ P₂ ((E - 1) + m) y c + salvettiDiff R n₂ ((E - 1) + m) u c.1 =
          (z₁ - z₂).1 c
        rw [hu]
        have hc : P₂ ((E - 1) + (m + 1)) c.1 := c.2
        simp [wE, w, blockExtend, hc]
    · intro q
      induction q using Submodule.Quotient.induction_on with | _ z =>
      obtain ⟨f, hf⟩ := hsurj_cochain k z.1
      let df := blockDiff R n₂ P₂ ((E - 1) + k) f
      have hdf_rest : rest (k + 1) df = 0 := by
        simp only [df, hcomm k f, hf, LinearMap.mem_ker.mp z.2]
      let dfE := blockExtend R n₂ P₂ ((E - 1) + (k + 1)) df
      have hdfES : ∀ c, ¬ (P₂ ((E - 1) + (k + 1)) c ∧ c.1.getLast? ≠ some E) → dfE c = 0 :=
        hker_vanish (k + 1) df hdf_rest
      have hddfE : salvettiDiff R n₂ ((E - 1) + (k + 1)) dfE = 0 := by
        rw [salvettiDiff_blockExtend R n₂ P₂ hP₂]
        have hdd : blockDiff R n₂ P₂ ((E - 1) + (k + 1)) df = 0 := hdd_block ((E - 1) + k) f
        rw [hdd, map_zero]
      obtain ⟨w, hwS, hw⟩ := hker_exact.2 ((E - 1) + k) dfE hdfES hddfE
      let wB := blockRestrict R n₂ P₂ ((E - 1) + k) w
      have hwB_diff : blockDiff R n₂ P₂ ((E - 1) + k) wB = df := by
        funext c
        have h1 := congrFun (blockDiff_comp_blockRestrict R n₂ P₂ hP₂ ((E - 1) + k) w) c
        rw [h1]
        change salvettiDiff R n₂ ((E - 1) + k) w c.1 = df c
        rw [hw]
        have hc2 : P₂ ((E - 1) + (k + 1)) c.1 := c.2
        change (if h : P₂ ((E - 1) + (k + 1)) c.1 then df ⟨c.1, h⟩ else 0) = df c
        simp [hc2]
      have hwB_rest : rest k wB = 0 := by
        funext c
        change w (appComp k c.1) = 0
        refine hwS (appComp k c.1) ?_
        intro h
        exact h.2 (by simp [appComp])
      let z' : blockZ R n₂ P₂ ((E - 1) + k) := ⟨f - wB, by
        rw [LinearMap.mem_ker, map_sub, hwB_diff, sub_self]⟩
      refine ⟨Submodule.Quotient.mk z', ?_⟩
      change Submodule.Quotient.mk ⟨rest k z'.1, _⟩ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      simp only [Submodule.mem_comap, Submodule.coe_subtype]
      have hval : rest k z'.1 = z.1 := by
        simp only [z', map_sub, hf, hwB_rest, sub_zero]
      have hzero : (⟨rest k z'.1, by rw [hval]; exact z.2⟩ - z : blockZ R n₁ P₁ k).1 = 0 := by
        simp [hval]
      change _ ∈ blockB R n₁ P₁ k
      rw [hzero]
      exact Submodule.zero_mem _
  exact LinearEquiv.ofBijective toH hbij

/-- Explicit action of `blockAppendRestrictCohomology` on a cocycle class. -/
theorem blockAppendRestrictCohomology_mk (R : Type u) [CommRing R]
    {n₁ n₂ E : ℕ} (hE_pos : 1 ≤ E) (hn : n₂ = n₁ + E)
    (P₁ : ∀ k, SalvettiComp n₁ k → Prop) [∀ k, DecidablePred (P₁ k)]
    (P₂ : ∀ k, SalvettiComp n₂ k → Prop) [∀ k, DecidablePred (P₂ k)]
    (hP₂ : ∀ k (c : SalvettiComp n₂ (k + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P₂ k (splitComp c t ht a ha1 ha2) ↔ P₂ (k + 1) c))
    (hE_nonsplit : ∀ a, 1 ≤ a → a < E → (salvettiWeight a (E - a) : R) = 0)
    (hP_append : ∀ k (c : SalvettiComp n₁ k),
      P₁ k c ↔ P₂ ((E - 1) + k) ⟨c.1 ++ [E], by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact c.2.1 a ha
        · exact (List.mem_singleton.mp ha) ▸ hE_pos,
        by simp [c.2.2.1, hn],
        by simp only [List.length_append, List.length_cons, List.length_nil]
           have := c.2.2.2; omega⟩)
    (hker_exact :
      (∀ z : SalvettiCochain R n₂ 0,
        (∀ c, ¬ (P₂ 0 c ∧ c.1.getLast? ≠ some E) → z c = 0) →
        salvettiDiff R n₂ 0 z = 0 → z = 0) ∧
      (∀ m (z : SalvettiCochain R n₂ (m + 1)),
        (∀ c, ¬ (P₂ (m + 1) c ∧ c.1.getLast? ≠ some E) → z c = 0) →
        salvettiDiff R n₂ (m + 1) z = 0 →
        ∃ y : SalvettiCochain R n₂ m,
          (∀ c, ¬ (P₂ m c ∧ c.1.getLast? ≠ some E) → y c = 0) ∧
            salvettiDiff R n₂ m y = z))
    (k : ℕ) (z : blockZ R n₂ P₂ ((E - 1) + k))
    (hz' : (fun c : { c : SalvettiComp n₁ k // P₁ k c } ↦
        z.1 ⟨⟨c.1.1 ++ [E], by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact c.1.2.1 a ha
          · exact (List.mem_singleton.mp ha) ▸ hE_pos,
          by simp [c.1.2.2.1, hn],
          by simp only [List.length_append, List.length_cons, List.length_nil]
             have := c.1.2.2.2; omega⟩, (hP_append k c.1).mp c.2⟩) ∈ blockZ R n₁ P₁ k) :
    blockAppendRestrictCohomology R hE_pos hn P₁ P₂ hP₂ hE_nonsplit hP_append hker_exact k
        (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨_, hz'⟩ := by
  rfl

end Acyclicity

/-! ### 2. Parameterized Last-Index Matching -/

section LastIdxMatching

private def lastIdxWhere (p : ℕ → Bool) (l : List ℕ) : ℕ :=
  ((Finset.range l.length).filter fun i ↦ if h : i < l.length then p l[i] else false).sup id

private theorem lastIdxWhere_ge {p : ℕ → Bool} {l : List ℕ} {i : ℕ}
    (hi : i < l.length) (hp : p l[i] = true) :
    i ≤ lastIdxWhere p l := by
  refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_range, hi, ↓reduceDIte, hp, and_self]

private theorem lastIdxWhere_lt_and_true {p : ℕ → Bool} {l : List ℕ}
    (hex : ∃ a ∈ l, p a = true) :
    ∃ h : lastIdxWhere p l < l.length, p l[lastIdxWhere p l] = true := by
  let s := (Finset.range l.length).filter fun i ↦ if h : i < l.length then p l[i] else false
  obtain ⟨a, ha, hpa⟩ := hex
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hne : s.Nonempty := ⟨i, by simp [s, hi, hpa]⟩
  have hmem : s.max' hne ∈ s := Finset.max'_mem s hne
  have heq : lastIdxWhere p l = s.max' hne := by
    change s.sup id = s.max' hne
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun j hj ↦ Finset.le_max' s j hj
    · exact Finset.le_sup (f := id) hmem
  rw [heq]
  have hmem' := Finset.mem_filter.mp hmem
  have hlt : s.max' hne < l.length := Finset.mem_range.mp hmem'.1
  refine ⟨hlt, ?_⟩
  simpa [hlt] using hmem'.2

private theorem getElem_gt_lastIdxWhere {p : ℕ → Bool} {l : List ℕ} {i : ℕ}
    (hi : i < l.length) (hgt : lastIdxWhere p l < i) :
    p l[i] = false := by
  cases h : p l[i] with
  | false => rfl
  | true =>
    have := lastIdxWhere_ge hi h
    omega

private theorem lastIdxWhere_eq_of_spec {p : ℕ → Bool} {l : List ℕ} {j : ℕ}
    (hj : j < l.length) (hpj : p l[j] = true)
    (hgt : ∀ i (hi : i < l.length), j < i → p l[i] = false) :
    lastIdxWhere p l = j := by
  refine le_antisymm ?_ (lastIdxWhere_ge hj hpj)
  refine Finset.sup_le fun i hi ↦ ?_
  change i ≤ j
  have hi' := Finset.mem_filter.mp hi
  have hilt : i < l.length := Finset.mem_range.mp hi'.1
  by_contra hnot
  have hlt : j < i := by omega
  have hfalse := hgt i hilt hlt
  have htrue : p l[i] = true := by simpa [hilt] using hi'.2
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-- `getLast?` of a nonempty list equals `some` of its final entry. -/
private theorem getLast?_eq_getElem_sub_one {l : List ℕ} (h : 0 < l.length) :
    l.getLast? = some l[l.length - 1] := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos h
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]

/-- Parameterized last-index discrete Morse matching acyclicity for any split-closed block `P`. -/
theorem exact_of_lastIdx_matching (R : Type u) [CommRing R] (n : ℕ)
    (p : ℕ → Bool) (E : ℕ) (hE_pos : 1 ≤ E) (hpE : p E = true)
    (P : ∀ k, SalvettiComp n k → Prop)
    (hP_has_p : ∀ k c, P k c → ∃ a ∈ c.1, p a = true)
    (hP_ge_E : ∀ k c, P k c → ∀ a ∈ c.1, E ≤ a)
    (hP_split : ∀ k (c : SalvettiComp n (k + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P k (splitComp c t ht a ha1 ha2) ↔ P (k + 1) c))
    (hP_merge : ∀ k (c : SalvettiComp n k) t (ht : t + 1 < c.1.length),
      P k c → c.1[t] = E → p c.1[t + 1] = false → P (k + 1) (mergeComp c t ht))
    (hp_split : ∀ k (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length) (a : ℕ),
      1 ≤ a → a < c.1[t] →
      P (k + 1) c → (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      ((p a = true ∨ p (c.1[t] - a) = true) ↔ p c.1[t] = true) ∧
      ¬ (p a = true ∧ p (c.1[t] - a) = true))
    (hp_add_E : ∀ b, E ≤ b → p b = false → p (E + b) = true)
    (hp_sub_E : ∀ a, E < a → p a = true → p (a - E) = false)
    (hE_nonsplit : ∀ a, 1 ≤ a → a < E → (salvettiWeight a (E - a) : R) = 0)
    (hw_E_unit : ∀ a, E < a → p a = true → IsUnit (salvettiWeight E (a - E) : R)) :
    (∀ z : SalvettiCochain R n 0,
      (∀ c, ¬ (P 0 c ∧ c.1.getLast? ≠ some E) → z c = 0) →
      salvettiDiff R n 0 z = 0 → z = 0) ∧
    (∀ m (z : SalvettiCochain R n (m + 1)),
      (∀ c, ¬ (P (m + 1) c ∧ c.1.getLast? ≠ some E) → z c = 0) →
      salvettiDiff R n (m + 1) z = 0 →
      ∃ y : SalvettiCochain R n m,
        (∀ c, ¬ (P m c ∧ c.1.getLast? ≠ some E) → y c = 0) ∧
          salvettiDiff R n m y = z) := by
  by_cases hsub : Subsingleton R
  · constructor
    · intro z _ _; funext c; exact Subsingleton.elim _ _
    · intro m z _ _; exact ⟨0, fun _ _ ↦ rfl, funext fun c ↦ Subsingleton.elim _ _⟩
  have hne_zero_of_isUnit : ∀ r : R, IsUnit r → r ≠ 0 := by
    intro r hr h0
    rw [h0] at hr
    exact hsub (subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hr))
  let S (k : ℕ) (c : SalvettiComp n k) : Prop := P k c ∧ c.1.getLast? ≠ some E
  let isTypeD (k : ℕ) (c : SalvettiComp n k) : Prop :=
    c.1.getD (lastIdxWhere p c.1) 0 = E
  let level (k : ℕ) (c : SalvettiComp n k) : ℕ :=
    (c.1.getD (lastIdxWhere p c.1) 0 - E) + (c.1.drop (lastIdxWhere p c.1 + 1)).sum
  have hD_succ_lt : ∀ k (c : SalvettiComp n k), S k c → isTypeD k c →
      lastIdxWhere p c.1 + 1 < c.1.length := by
    intro k c hS hD
    obtain ⟨hlt, _⟩ := lastIdxWhere_lt_and_true (hP_has_p k c hS.1)
    have hget : c.1[lastIdxWhere p c.1]'hlt = E := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, hlt] using hD
    by_contra hnot
    have heq : lastIdxWhere p c.1 = c.1.length - 1 := by omega
    exact hS.2 (by
      rw [getLast?_eq_getElem_sub_one (by omega)]
      simpa [heq] using congrArg some hget)
  have hU_gt_E : ∀ k (c : SalvettiComp n k), S k c → ¬ isTypeD k c →
      ∃ hlt : lastIdxWhere p c.1 < c.1.length, E < c.1[lastIdxWhere p c.1]'hlt := by
    intro k c hS hU
    obtain ⟨hlt, _⟩ := lastIdxWhere_lt_and_true (hP_has_p k c hS.1)
    have hge := hP_ge_E k c hS.1 _ (List.getElem_mem hlt)
    have hne : c.1[lastIdxWhere p c.1]'hlt ≠ E := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, hlt] using hU
    exact ⟨hlt, by omega⟩
  let up (k : ℕ) (c : SalvettiComp n k) (hS : S k c) (hD : isTypeD k c) :
      SalvettiComp n (k + 1) :=
    mergeComp c (lastIdxWhere p c.1) (hD_succ_lt k c hS hD)
  let down (k : ℕ) (c : SalvettiComp n (k + 1)) (hS : S (k + 1) c) (hU : ¬ isTypeD (k + 1) c) :
      SalvettiComp n k :=
    splitComp c (lastIdxWhere p c.1) (hU_gt_E (k + 1) c hS hU).1 E hE_pos
      (hU_gt_E (k + 1) c hS hU).2
  have hup_val : ∀ k c hS hD,
      (up k c hS hD).1 = mergeList c.1 (lastIdxWhere p c.1) :=
    fun _ _ _ _ ↦ coe_mergeComp _ _ _
  have hdown_val : ∀ k c hS hU,
      (down k c hS hU).1 = splitList c.1 (lastIdxWhere p c.1) E :=
    fun _ _ _ _ ↦ coe_splitComp _ _ _ _ _ _
  have hup_lastIdx : ∀ k c hS hD, lastIdxWhere p (up k c hS hD).1 = lastIdxWhere p c.1 := by
    intro k c hS hD
    rw [hup_val k c hS hD]
    have hlt1 := hD_succ_lt k c hS hD
    have hlt0 : lastIdxWhere p c.1 < c.1.length := by omega
    have hlen : (mergeList c.1 (lastIdxWhere p c.1)).length = c.1.length - 1 :=
      mergeList_length hlt1
    have hget0 : c.1[lastIdxWhere p c.1]'hlt0 = E := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, hlt0] using hD
    have hfalse1 : p c.1[lastIdxWhere p c.1 + 1] = false :=
      getElem_gt_lastIdxWhere hlt1 (by omega)
    have hge1 : E ≤ c.1[lastIdxWhere p c.1 + 1] := hP_ge_E k c hS.1 _ (List.getElem_mem hlt1)
    refine lastIdxWhere_eq_of_spec (by omega) ?_ ?_
    · rw [getElem_mergeList_eq hlt1, hget0]; exact hp_add_E _ hge1 hfalse1
    · intro i hi hgt
      rw [getElem_mergeList_gt hlt1 hgt hi]; exact getElem_gt_lastIdxWhere (by omega) (by omega)
  have hup_S : ∀ k c hS hD, S (k + 1) (up k c hS hD) := by
    intro k c hS hD
    have hlt1 := hD_succ_lt k c hS hD
    have hlt0 : lastIdxWhere p c.1 < c.1.length := by omega
    have hget0 : c.1[lastIdxWhere p c.1]'hlt0 = E := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, hlt0] using hD
    have hfalse1 : p c.1[lastIdxWhere p c.1 + 1] = false :=
      getElem_gt_lastIdxWhere hlt1 (by omega)
    refine ⟨hP_merge k c _ hlt1 hS.1 hget0 hfalse1, ?_⟩
    rw [hup_val k c hS hD]
    have hlen : (mergeList c.1 (lastIdxWhere p c.1)).length = c.1.length - 1 :=
      mergeList_length hlt1
    rw [getLast?_eq_getElem_sub_one (by omega)]
    intro heq
    have hval := Option.some.inj heq
    by_cases hlast : lastIdxWhere p c.1 + 1 = c.1.length - 1
    · have hidx : (mergeList c.1 (lastIdxWhere p c.1)).length - 1 = lastIdxWhere p c.1 := by omega
      have hge1 : E ≤ c.1[lastIdxWhere p c.1 + 1] := hP_ge_E k c hS.1 _ (List.getElem_mem hlt1)
      have hval' : (mergeList c.1 (lastIdxWhere p c.1))[lastIdxWhere p c.1]'(by omega) = E := by
        simpa [hidx] using hval
      rw [getElem_mergeList_eq hlt1, hget0] at hval'; omega
    · have hgt : lastIdxWhere p c.1 < (mergeList c.1 (lastIdxWhere p c.1)).length - 1 := by omega
      have hval' : c.1[(mergeList c.1 (lastIdxWhere p c.1)).length - 1 + 1]'(by omega) = E := by
        rw [← getElem_mergeList_gt hlt1 hgt (by omega)]; exact hval
      have hsub' : (mergeList c.1 (lastIdxWhere p c.1)).length - 1 + 1 = c.1.length - 1 := by omega
      exact hS.2 (by
        rw [getLast?_eq_getElem_sub_one (by omega)]
        simpa [hsub'] using congrArg some hval')
  have hup_notD : ∀ k c hS hD, ¬ isTypeD (k + 1) (up k c hS hD) := by
    intro k c hS hD hD'
    have hlt1 := hD_succ_lt k c hS hD
    have hlt0 : lastIdxWhere p c.1 < c.1.length := by omega
    have hlen : (mergeList c.1 (lastIdxWhere p c.1)).length = c.1.length - 1 :=
      mergeList_length hlt1
    have hget0 : c.1[lastIdxWhere p c.1]'hlt0 = E := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, hlt0] using hD
    have hge1 : E ≤ c.1[lastIdxWhere p c.1 + 1] := hP_ge_E k c hS.1 _ (List.getElem_mem hlt1)
    dsimp only [isTypeD] at hD'
    rw [hup_lastIdx k c hS hD, hup_val k c hS hD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : lastIdxWhere p c.1 <
        (mergeList c.1 (lastIdxWhere p c.1)).length),
      Option.getD_some, getElem_mergeList_eq hlt1, hget0] at hD'
    omega
  have hdown_lastIdx : ∀ k c hS hU, lastIdxWhere p (down k c hS hU).1 = lastIdxWhere p c.1 := by
    intro k c hS hU
    rw [hdown_val k c hS hU]
    obtain ⟨hlt, hgt⟩ := hU_gt_E (k + 1) c hS hU
    obtain ⟨_, hptrue⟩ := lastIdxWhere_lt_and_true (hP_has_p (k + 1) c hS.1)
    have hlen : (splitList c.1 (lastIdxWhere p c.1) E).length = c.1.length + 1 :=
      length_splitList hlt
    refine lastIdxWhere_eq_of_spec (by omega) ?_ ?_
    · rw [getElem_splitList_eq hlt]; exact hpE
    · intro i hi higt
      by_cases heq : i = lastIdxWhere p c.1 + 1
      · subst heq; rw [getElem_splitList_succ hlt]; exact hp_sub_E _ hgt hptrue
      · rw [getElem_splitList_gt hlt (by omega) hi]
        exact getElem_gt_lastIdxWhere (by omega) (by omega)
  have hdown_S : ∀ k c hS hU, S k (down k c hS hU) := by
    intro k c hS hU
    obtain ⟨hlt, hgt⟩ := hU_gt_E (k + 1) c hS hU
    obtain ⟨_, hptrue⟩ := lastIdxWhere_lt_and_true (hP_has_p (k + 1) c hS.1)
    have hwu : IsUnit (salvettiWeight E (c.1[lastIdxWhere p c.1]'hlt - E) : R) :=
      hw_E_unit _ hgt hptrue
    have hPdown : P k (down k c hS hU) :=
      (hP_split k c _ hlt E hE_pos hgt (hne_zero_of_isUnit _ hwu)).mpr hS.1
    refine ⟨hPdown, ?_⟩
    rw [hdown_val k c hS hU]
    have hlen : (splitList c.1 (lastIdxWhere p c.1) E).length = c.1.length + 1 :=
      length_splitList hlt
    rw [getLast?_eq_getElem_sub_one (by omega)]
    intro heq
    have hval := Option.some.inj heq
    by_cases hlast : lastIdxWhere p c.1 = c.1.length - 1
    · have hidx : (splitList c.1 (lastIdxWhere p c.1) E).length - 1 =
          lastIdxWhere p c.1 + 1 := by omega
      have hval' :
          (splitList c.1 (lastIdxWhere p c.1) E)[lastIdxWhere p c.1 + 1]'(by omega) = E := by
        simpa [hidx] using hval
      rw [getElem_splitList_succ hlt] at hval'
      have hfalse := hp_sub_E _ hgt hptrue
      rw [hval', hpE] at hfalse; exact Bool.noConfusion hfalse
    · have hgt' : lastIdxWhere p c.1 + 1 <
          (splitList c.1 (lastIdxWhere p c.1) E).length - 1 := by omega
      have hval' : c.1[(splitList c.1 (lastIdxWhere p c.1) E).length - 1 - 1]'(by omega) = E := by
        rw [← getElem_splitList_gt (a := E) hlt hgt' (by omega)]; exact hval
      have hsub' : (splitList c.1 (lastIdxWhere p c.1) E).length - 1 - 1 = c.1.length - 1 := by
        omega
      exact hS.2 (by
        rw [getLast?_eq_getElem_sub_one (by omega)]
        simpa [hsub'] using congrArg some hval')
  have hdown_D : ∀ k c hS hU, isTypeD k (down k c hS hU) := by
    intro k c hS hU
    obtain ⟨hlt, _⟩ := hU_gt_E (k + 1) c hS hU
    have hlen : (splitList c.1 (lastIdxWhere p c.1) E).length = c.1.length + 1 :=
      length_splitList hlt
    dsimp only [isTypeD]
    rw [hdown_lastIdx k c hS hU, hdown_val k c hS hU, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : lastIdxWhere p c.1 <
        (splitList c.1 (lastIdxWhere p c.1) E).length),
      Option.getD_some, getElem_splitList_eq hlt]
  have hdown_up : ∀ k c hS hD,
      down k (up k c hS hD) (hup_S k c hS hD) (hup_notD k c hS hD) = c := by
    intro k c hS hD
    apply Subtype.ext
    have hlt1 := hD_succ_lt k c hS hD
    have hlt0 : lastIdxWhere p c.1 < c.1.length := by omega
    have hget0 : c.1[lastIdxWhere p c.1]'hlt0 = E := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, hlt0] using hD
    rw [hdown_val k (up k c hS hD) (hup_S k c hS hD) (hup_notD k c hS hD),
      hup_lastIdx k c hS hD, hup_val k c hS hD, ← hget0]
    exact splitList_mergeList hlt1
  have hup_down : ∀ k c hS hU,
      up k (down k c hS hU) (hdown_S k c hS hU) (hdown_D k c hS hU) = c := by
    intro k c hS hU
    apply Subtype.ext
    obtain ⟨hlt, hgt⟩ := hU_gt_E (k + 1) c hS hU
    rw [hup_val k (down k c hS hU) (hdown_S k c hS hU) (hdown_D k c hS hU),
      hdown_lastIdx k c hS hU, hdown_val k c hS hU]
    exact mergeList_splitList hlt (Nat.le_of_lt hgt)
  have hlevel_down : ∀ k c hS hU, level k (down k c hS hU) = level (k + 1) c := by
    intro k c hS hU
    obtain ⟨hlt, hgt⟩ := hU_gt_E (k + 1) c hS hU
    have hlen : (splitList c.1 (lastIdxWhere p c.1) E).length = c.1.length + 1 :=
      length_splitList hlt
    dsimp only [level]
    rw [hdown_lastIdx k c hS hU, hdown_val k c hS hU, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : lastIdxWhere p c.1 <
        (splitList c.1 (lastIdxWhere p c.1) E).length),
      List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some,
      getElem_splitList_eq hlt, drop_splitList_eq hlt, List.sum_cons, Nat.sub_self, zero_add]
  -- Analyze every nonzero-weight split `s` of `c ∈ S (k + 1)`
  have hsplit_level : ∀ k (c : SalvettiComp n (k + 1)) (hS : S (k + 1) c)
      (t : ℕ) (ht : t < c.1.length) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      let s := splitComp c t ht a ha1 ha2
      level k s ≤ level (k + 1) c ∧
      (¬ isTypeD (k + 1) c →
        (t ≠ lastIdxWhere p c.1 ∨ a ≠ E) →
        level k s < level (k + 1) c ∨ (level k s = level (k + 1) c ∧ ¬ isTypeD k s)) := by
    intro k c hS t ht a ha1 ha2 hw s
    obtain ⟨hq_lt, hq_true⟩ := lastIdxWhere_lt_and_true (hP_has_p (k + 1) c hS.1)
    set q := lastIdxWhere p c.1
    have hs_val : s.1 = splitList c.1 t a := coe_splitComp c t ht a ha1 ha2
    have hlen_s : (splitList c.1 t a).length = c.1.length + 1 := length_splitList ht
    have hPs : P k s := (hP_split k c t ht a ha1 ha2 hw).mpr hS.1
    have ha_ge_E : E ≤ a := hP_ge_E k s hPs a (by
      rw [hs_val]
      have hmem : (splitList c.1 t a)[t]'(by omega) ∈ splitList c.1 t a :=
        List.getElem_mem (by omega)
      rwa [getElem_splitList_eq ht] at hmem)
    have hb_ge_E : E ≤ c.1[t] - a := hP_ge_E k s hPs (c.1[t] - a) (by
      rw [hs_val]
      have hmem : (splitList c.1 t a)[t + 1]'(by omega) ∈ splitList c.1 t a :=
        List.getElem_mem (by omega)
      rwa [getElem_splitList_succ ht] at hmem)
    have hps := hp_split k c t ht a ha1 ha2 hS.1 hw
    by_cases hqt : q < t
    · -- Case 1: `t > q`, both `a` and `c[t] - a` have `p = false`, so `lastIdx s = q`
      have hct_f : p c.1[t] = false := getElem_gt_lastIdxWhere ht hqt
      have ha_f : p a = false := by
        cases h : p a with | false => rfl | true =>
          have := hps.1.mp (Or.inl h); rw [hct_f] at this; exact Bool.noConfusion this
      have hb_f : p (c.1[t] - a) = false := by
        cases h : p (c.1[t] - a) with | false => rfl | true =>
          have := hps.1.mp (Or.inr h); rw [hct_f] at this; exact Bool.noConfusion this
      have hls : lastIdxWhere p s.1 = q := by
        rw [hs_val]
        refine lastIdxWhere_eq_of_spec (by omega) ?_ ?_
        · rw [getElem_splitList_lt hqt (by omega) hq_lt]; exact hq_true
        · intro i hi hqi
          by_cases h1 : i < t
          · rw [getElem_splitList_lt h1 hi (by omega)]
            exact getElem_gt_lastIdxWhere (by omega) hqi
          · by_cases h2 : i = t
            · subst h2; rw [getElem_splitList_eq ht]; exact ha_f
            · by_cases h3 : i = t + 1
              · subst h3; rw [getElem_splitList_succ ht]; exact hb_f
              · rw [getElem_splitList_gt ht (by omega) hi]
                exact getElem_gt_lastIdxWhere (by omega) (by omega)
      have hget_s : (splitList c.1 t a)[q]'(by omega) = c.1[q]'hq_lt :=
        getElem_splitList_lt hqt (by omega) hq_lt
      have hlev : level k s = level (k + 1) c := by
        dsimp only [level]
        rw [hls, hs_val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : q < (splitList c.1 t a).length),
          List.getElem?_eq_getElem hq_lt, Option.getD_some, Option.getD_some, hget_s]
        congr 1; exact sum_drop_splitList_of_lt ht hqt (Nat.le_of_lt ha2)
      refine ⟨le_of_eq hlev, fun hU _ ↦ Or.inr ⟨hlev, fun hDs ↦ hU ?_⟩⟩
      dsimp only [isTypeD] at hDs ⊢
      rw [hls, hs_val, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : q < (splitList c.1 t a).length),
        Option.getD_some, hget_s] at hDs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some]
      exact hDs
    · by_cases htq : t < q
      · -- Case 2: `t < q`, so `lastIdx s = q + 1`, value and drop unchanged
        have hls : lastIdxWhere p s.1 = q + 1 := by
          rw [hs_val]
          refine lastIdxWhere_eq_of_spec (by omega) ?_ ?_
          · rw [getElem_splitList_gt ht (by omega) (by omega)]; simpa using hq_true
          · intro i hi hqi
            rw [getElem_splitList_gt ht (by omega) hi]
            exact getElem_gt_lastIdxWhere (by omega) (by omega)
        have hget_s : (splitList c.1 t a)[q + 1]'(by omega) = c.1[q]'hq_lt := by
          simpa using getElem_splitList_gt ht (by omega)
            (by omega : q + 1 < (splitList c.1 t a).length)
        have hlev : level k s = level (k + 1) c := by
          dsimp only [level]
          rw [hls, hs_val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : q + 1 < (splitList c.1 t a).length),
            List.getElem?_eq_getElem hq_lt, Option.getD_some, Option.getD_some, hget_s]
          congr 2; exact drop_splitList_of_gt ht htq
        refine ⟨le_of_eq hlev, fun hU _ ↦ Or.inr ⟨hlev, fun hDs ↦ hU ?_⟩⟩
        dsimp only [isTypeD] at hDs ⊢
        rw [hls, hs_val, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : q + 1 < (splitList c.1 t a).length),
          Option.getD_some, hget_s] at hDs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some]
        exact hDs
      · -- Case 3: `t = q`
        have hteq : t = q := by omega
        subst hteq
        cases ha_p : p a with
        | false =>
          -- Subcase 3a: `p a = false`, `p (c[q] - a) = true`, `lastIdx s = q + 1`, level drops
          have hb_t : p (c.1[q] - a) = true := by
            rcases hps.1.mpr hq_true with h | h
            · rw [ha_p] at h; exact Bool.noConfusion h
            · exact h
          have hls : lastIdxWhere p s.1 = q + 1 := by
            rw [hs_val]
            refine lastIdxWhere_eq_of_spec (by omega) ?_ ?_
            · rw [getElem_splitList_succ ht]; exact hb_t
            · intro i hi hqi
              rw [getElem_splitList_gt ht hqi hi]
              exact getElem_gt_lastIdxWhere (by omega) (by omega)
          have hlev_lt : level k s < level (k + 1) c := by
            dsimp only [level]
            rw [hls, hs_val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : q + 1 < (splitList c.1 q a).length),
              List.getElem?_eq_getElem ht, Option.getD_some, Option.getD_some,
              getElem_splitList_succ ht, drop_splitList_succ ht]
            change c.1[q] - a - E + (c.1.drop (q + 1)).sum <
              c.1[q] - E + (c.1.drop (q + 1)).sum
            omega
          exact ⟨Nat.le_of_lt hlev_lt, fun _ _ ↦ Or.inl hlev_lt⟩
        | true =>
          -- Subcase 3b: `p a = true`, `p (c[q] - a) = false`, `lastIdx s = q`, same level
          have hb_f : p (c.1[q] - a) = false := by
            cases h : p (c.1[q] - a) with
            | false => rfl
            | true => exact (hps.2 ⟨ha_p, h⟩).elim
          have hls : lastIdxWhere p s.1 = q := by
            rw [hs_val]
            refine lastIdxWhere_eq_of_spec (by omega) ?_ ?_
            · rw [getElem_splitList_eq ht]; exact ha_p
            · intro i hi hqi
              by_cases heq : i = q + 1
              · subst heq; rw [getElem_splitList_succ ht]; exact hb_f
              · rw [getElem_splitList_gt ht (by omega) hi]
                exact getElem_gt_lastIdxWhere (by omega) (by omega)
          have hlev : level k s = level (k + 1) c := by
            dsimp only [level]
            rw [hls, hs_val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : q < (splitList c.1 q a).length),
              List.getElem?_eq_getElem ht, Option.getD_some, Option.getD_some,
              getElem_splitList_eq ht, drop_splitList_eq ht, List.sum_cons]
            change a - E + (c.1[q] - a + (c.1.drop (q + 1)).sum) =
              c.1[q] - E + (c.1.drop (q + 1)).sum
            omega
          refine ⟨le_of_eq hlev, fun _ hne ↦ Or.inr ⟨hlev, fun hDs ↦ ?_⟩⟩
          have ha_ne : a ≠ E := hne.resolve_left (not_not.mpr rfl)
          dsimp only [isTypeD] at hDs
          rw [hls, hs_val, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : q < (splitList c.1 q a).length),
            Option.getD_some, getElem_splitList_eq ht] at hDs
          exact ha_ne hDs
  -- Construct the unit coefficient for Type D cells
  classical
  let unitCoeff (k : ℕ) (c : SalvettiComp n k) : Rˣ :=
    if h : S k c ∧ isTypeD k c then
      let t := lastIdxWhere p c.1
      let hlt1 := hD_succ_lt k c h.1 h.2
      let hfalse1 : p c.1[t + 1] = false := getElem_gt_lastIdxWhere hlt1 (by omega)
      let hge1 : E ≤ c.1[t + 1] := hP_ge_E k c h.1.1 _ (List.getElem_mem hlt1)
      let hu_sign : IsUnit ((-1 : R) ^ t) := IsUnit.pow t isUnit_one.neg
      let hu_w : IsUnit (salvettiWeight E c.1[t + 1] : R) := by
        have h' := hw_E_unit (E + c.1[t + 1]) (by omega) (hp_add_E _ hge1 hfalse1)
        simpa [Nat.add_sub_cancel_left] using h'
      (hu_sign.mul hu_w).unit
    else 1
  refine exact_of_matching R n n S isTypeD level up down unitCoeff hup_S hup_notD hdown_S hdown_D
    hdown_up hup_down hlevel_down ?_ ?_ ?_ ?_ ?_
  · -- `level k c ≤ n`
    intro k c hS
    obtain ⟨hlt, _⟩ := lastIdxWhere_lt_and_true (hP_has_p k c hS.1)
    simp only [level, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hdrop : c.1.drop (lastIdxWhere p c.1) =
        c.1[lastIdxWhere p c.1]'hlt :: c.1.drop (lastIdxWhere p c.1 + 1) :=
      List.drop_eq_getElem_cons hlt
    have htot := congrArg List.sum (List.take_append_drop (lastIdxWhere p c.1) c.1)
    rw [List.sum_append, hdrop, List.sum_cons, c.2.2.1] at htot
    omega
  · -- `S 0` has no Type U cells (in fact `S 0` is empty)
    intro c hS
    exfalso
    obtain ⟨a, ha, _⟩ := hP_has_p 0 c hS.1
    have hall1 := mem_salvettiComp_zero_eq_one c
    have hE1 : E = 1 := by have := hP_ge_E 0 c hS.1 a ha; have := hall1 a ha; omega
    have hne : 0 < c.1.length := List.length_pos_of_mem ha
    have hlast : c.1.getLast? = some E := by
      rw [getLast?_eq_getElem_sub_one hne, hE1, hall1 _ (List.getElem_mem (by omega))]
    exact hS.2 hlast
  · -- `hS_closed`
    intro k f hf c hnot
    refine salvettiDiff_eq_zero_of_splits_zero R fun t ht a ha1 ha2 hw ↦ ?_
    refine hf _ fun hSs ↦ hnot ?_
    have hPc : P (k + 1) c := (hP_split k c t ht a ha1 ha2 hw).mp hSs.1
    refine ⟨hPc, fun hlast ↦ hSs.2 ?_⟩
    have hne_c : 0 < c.1.length := by omega
    have hlast_val : c.1[c.1.length - 1]'(by omega) = E := by
      rw [getLast?_eq_getElem_sub_one hne_c] at hlast; exact Option.some.inj hlast
    have ht_lt : t < c.1.length - 1 := by
      by_contra hge
      have hteq : t = c.1.length - 1 := by omega
      subst hteq
      rw [hlast_val] at ha2 hw
      exact hw (hE_nonsplit a ha1 ha2)
    rw [coe_splitComp]
    have hlen_s : (splitList c.1 t a).length = c.1.length + 1 := length_splitList ht
    rw [getLast?_eq_getElem_sub_one (by omega)]
    rw [getElem_splitList_gt ht (by omega) (by omega)]
    have hidx : (splitList c.1 t a).length - 1 - 1 = c.1.length - 1 := by omega
    simpa [hidx] using congrArg some hlast_val
  · -- `hdiff_low`
    intro k f L hfS hflow c hSc hlev
    refine salvettiDiff_eq_zero_of_splits_zero R fun t ht a ha1 ha2 hw ↦ ?_
    by_cases hSs : S k (splitComp c t ht a ha1 ha2)
    · exact hflow _ hSs (lt_of_le_of_lt (hsplit_level k c hSc t ht a ha1 ha2 hw).1 hlev)
    · exact hfS _ hSs
  · -- `hdiff_eq`
    intro k f L hfS hflow hfU c hSc hUc hlev
    obtain ⟨hlt, hgt⟩ := hU_gt_E (k + 1) c hSc hUc
    rw [salvettiDiff_eq_single_split R (lastIdxWhere p c.1) hlt E hE_pos hgt]
    · have hSD : S k (down k c hSc hUc) ∧ isTypeD k (down k c hSc hUc) :=
        ⟨hdown_S k c hSc hUc, hdown_D k c hSc hUc⟩
      have hu_eq : ((unitCoeff k (down k c hSc hUc) : Rˣ) : R) =
          ((-1 : R) ^ lastIdxWhere p (down k c hSc hUc).1) *
            (salvettiWeight E
              ((down k c hSc hUc).1[lastIdxWhere p (down k c hSc hUc).1 + 1]'(hD_succ_lt k
                (down k c hSc hUc) hSD.1 hSD.2)) : R) := by
        dsimp only [unitCoeff]; simp only [hSD]; rfl
      have hlen_d : (splitList c.1 (lastIdxWhere p c.1) E).length = c.1.length + 1 :=
        length_splitList hlt
      have hget_d : (down k c hSc hUc).1[lastIdxWhere p (down k c hSc hUc).1 + 1]'(hD_succ_lt k
          (down k c hSc hUc) hSD.1 hSD.2) = c.1[lastIdxWhere p c.1]'hlt - E := by
        have h2 : lastIdxWhere p (splitList c.1 (lastIdxWhere p c.1) E) =
            lastIdxWhere p c.1 := by
          rw [← hdown_val k c hSc hUc]; exact hdown_lastIdx k c hSc hUc
        have h1 : (down k c hSc hUc).1[lastIdxWhere p (down k c hSc hUc).1 + 1]'(hD_succ_lt k
            (down k c hSc hUc) hSD.1 hSD.2) =
          (splitList c.1 (lastIdxWhere p c.1) E)[lastIdxWhere p c.1 + 1]'(by omega) := by
          simp only [hdown_val k c hSc hUc, h2]
        rw [h1, getElem_splitList_succ hlt]
      have hcoeff : ((-1 : R) ^ lastIdxWhere p c.1) *
          (salvettiWeight E (c.1[lastIdxWhere p c.1]'hlt - E) : R) =
          ((unitCoeff k (down k c hSc hUc) : Rˣ) : R) := by
        rw [hu_eq, hget_d, hdown_lastIdx k c hSc hUc]
      rw [hcoeff]
    · intro t ht a ha1 ha2 hne hw
      by_cases hSs : S k (splitComp c t ht a ha1 ha2)
      · rcases (hsplit_level k c hSc t ht a ha1 ha2 hw).2 hUc hne with hlt' | ⟨heq', hU'⟩
        · exact hflow _ hSs (hlev ▸ hlt')
        · exact hfU _ hSs (heq'.trans hlev) hU'
      · exact hfS _ hSs

end LastIdxMatching
end PaperLib.BraidGroup
