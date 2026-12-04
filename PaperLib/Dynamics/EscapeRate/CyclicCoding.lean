module

public import PaperLib.Dynamics.EscapeRate.Basic

/-!
# Frobenius Cyclic Coding and Overlapping Block Shifts for Irreducible Markov Shifts

This module constructs the Frobenius cyclic-period decomposition and overlapping `(d + m)`-block
shift coding for an irreducible finite-alphabet transition relation `T : ι → ι → Prop`, providing
the symbolic and Gibbs-measure reduction machinery for `PaperLib.Dynamics.EscapeRate`:

1. **Frobenius cyclic anchor decomposition (`Dynamics.CyclicDecomposition`)**:
   - Given `hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible` and an anchor symbol `a₀ : ι`, we
     extract the Frobenius period `d ≥ 1` of loop lengths at `a₀`, a Schur threshold `K₀`, and the
     cyclic residue class `cls : ι → ℕ` advancing by `+1 mod d` along `T`-edges.
   - The cyclic phase sets `phaseSet r = {x | cls (x.1 0) = r}` (`0 ≤ r < d`) partition
     `OneSidedMarkovSpace T` and each have measure `1 / d` under every shift-invariant probability
     measure `μ`.
2. **Overlapping `(d + m)`-block shifts (`Block`, `TBlock`, `flatten`, `unflatten`)**:
   - For `1 ≤ m ≤ d`, `Block m` consists of `T`-admissible words of length `d + m` starting in
     class `0`, with `m`-symbol overlap relation `TBlock m`. We prove under standard Lean axioms
     that
     `(Matrix.transitionMatrix ℝ (TBlock m)).IsPrimitive`.
   - `flatten` and `unflatten` conjugate `(OneSidedMarkovSpace (TBlock m), σ_block)` with the
     `d`-step return shift `(phaseSet 0, σ^[d])`, push `d • μ.restrict (phaseSet 0)` to a
     one-sided Gibbs measure `blockMeasure` for the `d`-step Birkhoff potential and pressure
     `d * P`, and preserve minimal periods and `Dynamics.escapeRateFactor`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Auxiliary Matrix Walk and Frobenius Period Lemmas -/

section MatrixWalks

private lemma natCast_pow_transitionMatrix_eq {A : Type*} [Fintype A] [DecidableEq A]
    (T : A → A → Prop) (n : ℕ) (a b : A) :
    (Matrix.transitionMatrix ℝ T ^ n) a b = ((Matrix.transitionMatrix ℕ T ^ n) a b : ℝ) := by
  have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ T ^ n) =
      Matrix.transitionMatrix ℝ T ^ n := by
    rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
  exact (congrFun (congrFun hmap a) b).symm

private lemma pow_transitionMatrix_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (T : A → A → Prop) (n : ℕ) (a b : A) :
    0 ≤ (Matrix.transitionMatrix ℝ T ^ n) a b := by
  rw [natCast_pow_transitionMatrix_eq]; exact Nat.cast_nonneg _

private lemma pow_transitionMatrix_pos_mul {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {m n : ℕ} {a b c : A}
    (h1 : 0 < (Matrix.transitionMatrix ℝ T ^ m) a b)
    (h2 : 0 < (Matrix.transitionMatrix ℝ T ^ n) b c) :
    0 < (Matrix.transitionMatrix ℝ T ^ (m + n)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum (fun x _ ↦
    mul_nonneg (pow_transitionMatrix_nonneg T m a x) (pow_transitionMatrix_nonneg T n x c))
    (Finset.mem_univ b))

private lemma exists_isMarkovWord_of_pow_pos {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {r : ℕ} {a b : A} (hpos : 0 < (Matrix.transitionMatrix ℝ T ^ r) a b) :
    ∃ v : Fin (r + 1) → A, IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b := by
  rw [natCast_pow_transitionMatrix_eq, pow_transitionMatrix_nat_apply_eq_card] at hpos
  have hcard_pos := Nat.cast_pos.mp hpos; by_contra! hall
  have hemp : IsEmpty {v : Fin (r + 1) → A | IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b} :=
    ⟨fun ⟨v, hv⟩ ↦ hall v hv.1 hv.2.1 hv.2.2⟩
  rw [@Nat.card_of_isEmpty _ hemp] at hcard_pos; exact lt_irrefl 0 hcard_pos

private lemma pow_transitionMatrix_pos_of_isMarkovWord {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {r : ℕ} {a b : A} (v : Fin (r + 1) → A) (hv : IsMarkovWord T v)
    (hv0 : v 0 = a) (hvr : v (Fin.last r) = b) :
    0 < (Matrix.transitionMatrix ℝ T ^ r) a b := by
  rw [natCast_pow_transitionMatrix_eq, pow_transitionMatrix_nat_apply_eq_card]
  exact Nat.cast_pos.mpr (@Nat.card_pos _ ⟨⟨v, hv, hv0, hvr⟩⟩ _)

private lemma exists_period_and_schur_threshold {S : Set ℕ} (hne : S.Nonempty)
    (hpos : ∀ n ∈ S, 0 < n) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) :
    ∃ d : ℕ, 0 < d ∧ (∀ n ∈ S, d ∣ n) ∧ ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → k * d ∈ S := by
  classical
  have hmul : ∀ {a : ℕ}, a ∈ S → ∀ k : ℕ, 1 ≤ k → k * a ∈ S := fun {a} ha k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simpa using ha
      · rw [Nat.succ_mul]; exact hadd _ (ih hkpos) _ ha
  obtain ⟨c, hcS⟩ := hne
  let H : AddSubgroup ℤ :=
    { carrier := {z : ℤ | ∃ p ∈ S, ∃ q ∈ S, z = (p : ℤ) - (q : ℤ)}
      zero_mem' := ⟨c, hcS, c, hcS, (sub_self _).symm⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ + p₂, hadd p₁ hp₁ p₂ hp₂, q₁ + q₂, hadd q₁ hq₁ q₂ hq₂, by push_cast; ring⟩
      neg_mem' := by rintro _ ⟨p, hp, q, hq, rfl⟩; exact ⟨q, hq, p, hp, by ring⟩ }
  have hS_mem : ∀ n ∈ S, (n : ℤ) ∈ H := fun n hn ↦
    ⟨n + c, hadd n hn c hcS, c, hcS, by push_cast; ring⟩
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ H := ⟨c, hpos c hcS, hS_mem c hcS⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_mem : (d : ℤ) ∈ H := (Nat.find_spec hex).2
  have hd_dvd : ∀ n ∈ S, d ∣ n := fun n hn ↦ by
    by_contra hndvd
    have hrem_pos : 0 < n % d := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_mem : ((n % d : ℕ) : ℤ) ∈ H := by
      have h1 : (n / d) * d + n % d = n := by rw [mul_comm]; exact Nat.div_add_mod n d
      have hdiv_eq : ((n % d : ℕ) : ℤ) = (n : ℤ) - ((n / d : ℕ) : ℤ) * (d : ℤ) := by
        have : ((n / d : ℕ) : ℤ) * (d : ℤ) + ((n % d : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
        linarith
      rw [hdiv_eq]
      exact H.sub_mem (hS_mem n hn) (by simpa [zsmul_eq_mul] using H.zsmul_mem hd_mem (n / d : ℕ))
    exact Nat.find_min hex (Nat.mod_lt n hd_pos) ⟨hrem_pos, hrem_mem⟩
  obtain ⟨p, hpS, q, hqS, hpq⟩ := hd_mem
  have hp_eq : p = q + d := by omega
  obtain ⟨r, hr_eq⟩ := hd_dvd q hqS
  have hr_pos : 0 < r := by
    have := hpos q hqS; by_contra hr0; rw [show r = 0 by omega, mul_zero] at hr_eq; omega
  refine ⟨d, hd_pos, hd_dvd, r * r, fun k hk ↦ ?_⟩
  let a := k / r; let b := k % r
  have hb_lt : b < r := Nat.mod_lt k hr_pos
  have ha_ge : r ≤ a := (Nat.le_div_iff_mul_le hr_pos).mpr hk
  have hab_eq : a * r + b = k := by have := Nat.div_add_mod k r; dsimp [a, b]; linarith
  have hk_decomp : k * d = (a - b) * q + b * p := by
    rw [hp_eq, hr_eq]
    have : (a - b) * (d * r) + b * (d * r + d) = (a * r + b) * d := by
      have hle : b ≤ a := hb_lt.le.trans ha_ge; zify [hle]; ring
    rw [this, hab_eq]
  rw [hk_decomp]
  rcases eq_or_lt_of_le (Nat.zero_le b) with hb0 | hbpos
  · rw [← hb0, zero_mul, add_zero]; exact hmul hqS (a - 0) (by omega)
  · exact hadd _ (hmul hqS (a - b) (by omega)) _ (hmul hpS b hbpos)

end MatrixWalks

/-! ### Frobenius Cyclic Classes and Overlapping `(d + m)`-Block Shifts -/

/-- Frobenius cyclic-period decomposition anchored at `a₀ : ι` for an irreducible transition
relation `T : ι → ι → Prop`. -/
structure CyclicDecomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ι → Prop) (a₀ : ι) where
  /-- Greatest common divisor `d ≥ 1` of positive return-walk lengths at `a₀`. -/
  d : ℕ
  hd_pos : 0 < d
  /-- Schur threshold above which every multiple `k * d` (`k ≥ K₀`) is a return length at `a₀`. -/
  K₀ : ℕ
  hSchur : ∀ k : ℕ, K₀ ≤ k → 0 < k * d ∧ 0 < (Matrix.transitionMatrix ℝ T ^ (k * d)) a₀ a₀
  /-- Chosen positive walk length from `a₀` to each symbol `a : ι`. -/
  wf : ι → ℕ
  hwf : ∀ a, 0 < wf a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wf a) a₀ a
  /-- Chosen positive walk length from each symbol `a : ι` back to `a₀`. -/
  wt : ι → ℕ
  hwt : ∀ a, 0 < wt a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wt a) a a₀
  hcls_a₀ : wf a₀ % d = 0
  hcls_walk : ∀ {a b : ι} {n : ℕ}, 0 < (Matrix.transitionMatrix ℝ T ^ n) a b →
    (wf a % d + n) % d = wf b % d

namespace CyclicDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ι → Prop} {a₀ : ι}

/-- Cyclic residue class in `{0, ..., d - 1}` of symbol `a : ι`. -/
abbrev cls (D : CyclicDecomposition T a₀) (a : ι) : ℕ := D.wf a % D.d

lemma cls_a₀ (D : CyclicDecomposition T a₀) : D.cls a₀ = 0 := D.hcls_a₀

lemma cls_lt (D : CyclicDecomposition T a₀) (a : ι) : D.cls a < D.d := Nat.mod_lt _ D.hd_pos

lemma cls_step (D : CyclicDecomposition T a₀) {a b : ι} (hab : T a b) :
    (D.cls a + 1) % D.d = D.cls b :=
  D.hcls_walk (by simp [hab])

lemma cls_shift_iterate (D : CyclicDecomposition T a₀) (x : OneSidedMarkovSpace T) (k : ℕ) :
    D.cls (((oneSidedMarkovShift T)^[k] x).1 0) = (D.cls (x.1 0) + k) % D.d := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (D.cls_lt _)]
  | succ k ih =>
    have hstep :
        T (((oneSidedMarkovShift T)^[k] x).1 0) (((oneSidedMarkovShift T)^[k + 1] x).1 0) := by
      simpa [oneSidedMarkovShift_iterate_val_apply] using x.2 k
    rw [← D.cls_step hstep, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Construct `CyclicDecomposition` from irreducibility of `Matrix.transitionMatrix ℝ T`. -/
noncomputable def ofIrreducible (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a₀ : ι) :
    CyclicDecomposition T a₀ := by
  classical
  have hirr' := (Matrix.isIrreducible_iff_exists_pow_pos
    (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr
  let Cyc : Set ℕ := {n : ℕ | 0 < n ∧ 0 < (Matrix.transitionMatrix ℝ T ^ n) a₀ a₀}
  have hCyc_ne : Cyc.Nonempty := by obtain ⟨n, hn, hp⟩ := hirr' a₀ a₀; exact ⟨n, hn, hp⟩
  have hCyc_add : ∀ m ∈ Cyc, ∀ n ∈ Cyc, m + n ∈ Cyc := fun m hm n hn ↦
    ⟨Nat.add_pos_left hm.1 n, pow_transitionMatrix_pos_mul hm.2 hn.2⟩
  have hex := exists_period_and_schur_threshold hCyc_ne (fun _ h ↦ h.1) hCyc_add
  let d : ℕ := hex.choose
  have hd_pos : 0 < d := hex.choose_spec.1
  have hd_dvd : ∀ n ∈ Cyc, d ∣ n := hex.choose_spec.2.1
  let K₀ : ℕ := hex.choose_spec.2.2.choose
  have hSchur : ∀ k : ℕ, K₀ ≤ k → k * d ∈ Cyc := hex.choose_spec.2.2.choose_spec
  let wf (a : ι) : ℕ := (hirr' a₀ a).choose
  have hwf (a : ι) : 0 < wf a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wf a) a₀ a :=
    (hirr' a₀ a).choose_spec
  let wt (a : ι) : ℕ := (hirr' a a₀).choose
  have hwt (a : ι) : 0 < wt a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wt a) a a₀ :=
    (hirr' a a₀).choose_spec
  exact
    { d, hd_pos, K₀, hSchur, wf, hwf, wt, hwt
      hcls_a₀ := Nat.mod_eq_zero_of_dvd (hd_dvd (wf a₀) (hwf a₀))
      hcls_walk := fun {a b n} hw ↦ by
        have h1 : d ∣ wf a + n + wt b := hd_dvd _ ⟨by have := (hwf a).1; omega,
          pow_transitionMatrix_pos_mul (pow_transitionMatrix_pos_mul (hwf a).2 hw) (hwt b).2⟩
        have h2 : d ∣ wf b + wt b := hd_dvd _ ⟨by have := (hwf b).1; omega,
          pow_transitionMatrix_pos_mul (hwf b).2 (hwt b).2⟩
        have hm1 : (wf a + n + wt b) % d = (wf b + wt b) % d := by
          rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]
        have hme := Nat.ModEq.add_right_cancel' (wt b) hm1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hme }

/-- Cyclic phase class `C_r = {x ∈ OneSidedMarkovSpace T | D.cls (x.1 0) = r}`. -/
@[expose] def phaseSet (D : CyclicDecomposition T a₀) (r : ℕ) : Set (OneSidedMarkovSpace T) :=
  {x | D.cls (x.1 0) = r}

lemma phaseSet_def (D : CyclicDecomposition T a₀) (r : ℕ) :
    D.phaseSet r = {x | D.cls (x.1 0) = r} := rfl

@[simp] lemma mem_phaseSet_iff (D : CyclicDecomposition T a₀) (r : ℕ)
    (x : OneSidedMarkovSpace T) :
    x ∈ D.phaseSet r ↔ D.cls (x.1 0) = r := Iff.rfl

lemma measurableSet_phaseSet [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) (r : ℕ) : MeasurableSet (D.phaseSet r) := by
  rw [show D.phaseSet r = (fun x : OneSidedMarkovSpace T ↦ x.1 0) ⁻¹' {a : ι | D.cls a = r} by
    ext x; simp [phaseSet]]
  refine MeasurableSet.preimage ?_ (measurable_val_apply_oneSided T 0)
  exact Set.biUnion_of_singleton {a : ι | D.cls a = r} ▸
    (Set.toFinite _).measurableSet_biUnion fun a _ ↦ measurableSet_singleton a

lemma preimage_shift_phaseSet (D : CyclicDecomposition T a₀) {r : ℕ} (hr : r < D.d) :
    oneSidedMarkovShift T ⁻¹' D.phaseSet ((r + 1) % D.d) = D.phaseSet r := by
  ext x
  change D.cls ((oneSidedMarkovShift T x).1 0) = (r + 1) % D.d ↔ D.cls (x.1 0) = r
  have hst : (D.cls (x.1 0) + 1) % D.d = D.cls ((oneSidedMarkovShift T x).1 0) :=
    D.cls_step (x.2 0)
  rw [← hst]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hlt := D.cls_lt (x.1 0)
  by_cases hr1 : r + 1 < D.d <;> by_cases hx1 : D.cls (x.1 0) + 1 < D.d
  · rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hx1] at h; omega
  · have : D.cls (x.1 0) + 1 = D.d := by omega
    rw [Nat.mod_eq_of_lt hr1, this, Nat.mod_self] at h; omega
  · have : r + 1 = D.d := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hx1] at h; omega
  · omega

/-- Every shift-invariant probability measure assigns measure `1 / d` to `D.phaseSet 0`. -/
theorem phaseSet_zero_measure [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    μ (D.phaseSet 0) = (D.d : ℝ≥0∞)⁻¹ ∧ μ.real (D.phaseSet 0) = 1 / (D.d : ℝ) := by
  have hstep (r : ℕ) (hr : r < D.d) : μ (D.phaseSet ((r + 1) % D.d)) = μ (D.phaseSet r) := by
    rw [← hmp.measure_preimage (D.measurableSet_phaseSet _).nullMeasurableSet,
      D.preimage_shift_phaseSet hr]
  have heq (r : ℕ) (hr : r < D.d) : μ (D.phaseSet r) = μ (D.phaseSet 0) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have hlt : r < D.d := Nat.lt_of_succ_lt hr
      have := hstep r hlt; rwa [Nat.mod_eq_of_lt hr, ih hlt] at this
  have hunion : (⋃ r ∈ Finset.range D.d, D.phaseSet r) = univ := by
    ext x; simp [phaseSet, D.cls_lt]
  have hdisj : (Finset.range D.d : Set ℕ).PairwiseDisjoint D.phaseSet :=
    fun r₁ _ r₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hsum : (D.d : ℝ≥0∞) * μ (D.phaseSet 0) = 1 := by
    have h1 : μ (⋃ r ∈ Finset.range D.d, D.phaseSet r) = 1 := by rw [hunion, measure_univ]
    rw [measure_biUnion_finset hdisj (fun r _ ↦ D.measurableSet_phaseSet r),
      Finset.sum_congr rfl (fun r hr ↦ heq r (Finset.mem_range.mp hr)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  have hd0 : (D.d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr D.hd_pos.ne'
  have hdt : (D.d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D.d
  have hμ0 : μ (D.phaseSet 0) = (D.d : ℝ≥0∞)⁻¹ := by
    rw [← one_mul (D.d : ℝ≥0∞)⁻¹, ← hsum, mul_comm (D.d : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hd0 hdt, mul_one]
  exact ⟨hμ0, by rw [Measure.real, hμ0, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]⟩

/-- Length-`(D.d + m)` admissible blocks starting in cyclic class `0`. -/
abbrev Block (D : CyclicDecomposition T a₀) (m : ℕ) : Type _ :=
  {u : Fin (D.d + m) → ι //
    (∀ j : ℕ, (hj : j + 1 < D.d + m) → T (u ⟨j, by omega⟩) (u ⟨j + 1, hj⟩)) ∧
      D.cls (u ⟨0, Nat.add_pos_left D.hd_pos m⟩) = 0}

/-- Canonical product-subtype singleton measurability on `D.Block m` inherited from `ι`. -/
instance instMeasurableSingletonClassBlock [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) (m : ℕ) : MeasurableSingletonClass (D.Block m) where
  measurableSet_singleton b := by
    rw [show ({b} : Set (D.Block m)) =
        ⋂ j : Fin (D.d + m), (fun u : D.Block m ↦ u.1 j) ⁻¹' {b.1 j} by
      ext u; simp [Subtype.ext_iff, funext_iff]]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage ((measurable_pi_apply j).comp measurable_subtype_coe)

/-- `m`-symbol overlap transition relation on `D.Block m`: the suffix of length `m` of `u` (at
indices `D.d .. D.d + m - 1`) coincides with the prefix of length `m` of `v` (`0 .. m - 1`). -/
@[expose] def TBlock (D : CyclicDecomposition T a₀) (m : ℕ) (u v : D.Block m) : Prop :=
  ∀ j : Fin m, u.1 ⟨D.d + j.1, Nat.add_lt_add_left j.2 D.d⟩ =
    v.1 ⟨j.1, Nat.lt_add_left D.d j.2⟩

lemma tBlock_def (D : CyclicDecomposition T a₀) (m : ℕ) (u v : D.Block m) :
    D.TBlock m u v =
      (∀ j : Fin m, u.1 ⟨D.d + j.1, Nat.add_lt_add_left j.2 D.d⟩ =
        v.1 ⟨j.1, Nat.lt_add_left D.d j.2⟩) := rfl

@[simp] lemma tBlock_iff (D : CyclicDecomposition T a₀) (m : ℕ) (u v : D.Block m) :
    D.TBlock m u v ↔
      ∀ j : Fin m, u.1 ⟨D.d + j.1, Nat.add_lt_add_left j.2 D.d⟩ =
        v.1 ⟨j.1, Nat.lt_add_left D.d j.2⟩ := Iff.rfl

lemma cls_block (D : CyclicDecomposition T a₀) {m : ℕ} (u : D.Block m)
    (j : ℕ) (hj : j < D.d + m) : D.cls (u.1 ⟨j, hj⟩) = j % D.d := by
  induction j with
  | zero => simpa using u.2.2
  | succ k ih =>
    have hst := D.cls_step (u.2.1 k hj)
    rw [ih (by omega)] at hst
    rw [← hst, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- For every `1 ≤ m ≤ D.d`, the `m`-overlapping `(D.d + m)`-block shift transition matrix is
primitive. -/
theorem isPrimitive_TBlock (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    [Fintype (D.Block m)] [DecidableEq (D.Block m)] :
    (Matrix.transitionMatrix ℝ (D.TBlock m)).IsPrimitive := by
  have hd_pos := D.hd_pos
  let maxPair : ℕ := Finset.univ.sup fun p : ι × ι ↦ D.wt p.1 + D.wf p.2
  let Mpow : ℕ := maxPair + D.K₀ + 4
  have hM4 : 4 * D.d ≤ Mpow * D.d := Nat.mul_le_mul_right D.d (by omega : 4 ≤ Mpow)
  refine ⟨Matrix.transitionMatrix_nonneg ℝ (D.TBlock m), Mpow, by omega, fun u v ↦ ?_⟩
  let a : ι := u.1 ⟨D.d + m - 1, by omega⟩
  let b : ι := v.1 ⟨0, by omega⟩
  have hca : D.wf a % D.d = (D.d + m - 1) % D.d := D.cls_block u (D.d + m - 1) (by omega)
  have hcb : D.wf b % D.d = 0 := v.2.2
  have hsum_mod : (D.wt a + D.wf b + (m - 1)) % D.d = 0 := by
    have h1 := D.hcls_walk (D.hwt a).2
    rw [hca, D.hcls_a₀, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
    have h2 : (D.d + (m - 1 + D.wt a)) % D.d = 0 := by
      rwa [show D.d + m - 1 + D.wt a = D.d + (m - 1 + D.wt a) by omega] at h1
    rw [Nat.add_mod_left] at h2
    have hd1 : D.d ∣ m - 1 + D.wt a := Nat.dvd_of_mod_eq_zero h2
    have hd2 : D.d ∣ D.wf b := Nat.dvd_of_mod_eq_zero hcb
    exact Nat.mod_eq_zero_of_dvd (by
      simpa [show m - 1 + D.wt a + D.wf b = D.wt a + D.wf b + (m - 1) by omega] using
        dvd_add hd1 hd2)
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
  have hq_le : q ≤ maxPair + 1 := by
    have h3 : D.wt a + D.wf b ≤ maxPair :=
      Finset.le_sup (f := fun p : ι × ι ↦ D.wt p.1 + D.wf p.2) (Finset.mem_univ (a, b))
    have h4 : D.d * q ≤ maxPair + D.d := by omega
    have h6 : maxPair ≤ D.d * maxPair := Nat.le_mul_of_pos_left maxPair hd_pos
    nlinarith
  have hcyc : 0 < (Matrix.transitionMatrix ℝ T ^ ((Mpow - 1 - q) * D.d)) a₀ a₀ :=
    (D.hSchur (Mpow - 1 - q) (by omega)).2
  let L : ℕ := Mpow * D.d - (D.d + m - 1)
  have hL_eq : L + (D.d + m - 1) = Mpow * D.d := Nat.sub_add_cancel (by omega)
  have hL_ge2 : 2 ≤ L := by omega
  have hlen : D.wt a + (Mpow - 1 - q) * D.d + D.wf b = L := by
    have hqM : q + 1 ≤ Mpow := by omega
    have hmul : (Mpow - 1 - q) * D.d + D.d * q + D.d = Mpow * D.d := by
      calc (Mpow - 1 - q) * D.d + D.d * q + D.d
          = (Mpow - 1 - q + q + 1) * D.d := by ring
        _ = Mpow * D.d := congrArg (· * D.d) (by omega)
    omega
  have hwalk_pos : 0 < (Matrix.transitionMatrix ℝ T ^ L) a b := by
    rw [← hlen]
    exact pow_transitionMatrix_pos_mul (pow_transitionMatrix_pos_mul (D.hwt a).2 hcyc) (D.hwf b).2
  obtain ⟨wp, hwp, hwp0, hwpLast⟩ := exists_isMarkovWord_of_pow_pos hwalk_pos
  let W : Fin (Mpow * D.d + D.d + m) → ι := fun i ↦
    if hi1 : i.1 < D.d + m then u.1 ⟨i.1, hi1⟩
    else if hi2 : i.1 < Mpow * D.d then wp ⟨i.1 - (D.d + m - 1), by omega⟩
    else v.1 ⟨i.1 - Mpow * D.d, by have := i.2; omega⟩
  have hW_u {i : ℕ} (hi : i < D.d + m) (hb : i < Mpow * D.d + D.d + m) :
      W ⟨i, hb⟩ = u.1 ⟨i, hi⟩ := dite_eq_left hi
  have hW_m {i : ℕ} (hge : ¬ i < D.d + m) (hlt : i < Mpow * D.d)
      (hb : i < Mpow * D.d + D.d + m) :
      W ⟨i, hb⟩ = wp ⟨i - (D.d + m - 1), by omega⟩ := by
    dsimp only [W]; rw [dite_eq_right hge, dite_eq_left hlt]
  have hW_v {i : ℕ} (hge1 : ¬ i < D.d + m) (hge2 : ¬ i < Mpow * D.d)
      (hb : i < Mpow * D.d + D.d + m) :
      W ⟨i, hb⟩ = v.1 ⟨i - Mpow * D.d, by omega⟩ := by
    dsimp only [W]; rw [dite_eq_right hge1, dite_eq_right hge2]
  have hW_step (i : ℕ) (hi : i + 1 < Mpow * D.d + D.d + m) :
      T (W ⟨i, by omega⟩) (W ⟨i + 1, hi⟩) := by
    by_cases h1 : i + 1 < D.d + m
    · rw [hW_u (by omega) _, hW_u h1 _]; exact u.2.1 i h1
    · by_cases h2 : i < D.d + m
      · have hieq : i = D.d + m - 1 := by omega
        have h3 : i + 1 < Mpow * D.d := by omega
        rw [hW_u h2 _, hW_m h1 h3 _]
        have hst := hwp ⟨0, by omega⟩
        have h0 : wp 0 = u.1 ⟨i, h2⟩ := hwp0.trans (congrArg u.1 (Fin.ext hieq.symm))
        have hsucc : (⟨0, by omega⟩ : Fin L).succ = ⟨i + 1 - (D.d + m - 1), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [← h0]; exact hsucc ▸ hst
      · by_cases h3 : i + 1 < Mpow * D.d
        · rw [hW_m h2 (by omega) _, hW_m h1 h3 _]
          have hst := hwp ⟨i - (D.d + m - 1), by omega⟩
          exact (show (⟨i - (D.d + m - 1), by omega⟩ : Fin L).succ =
              ⟨i + 1 - (D.d + m - 1), by omega⟩ from Fin.ext (by simp; omega)) ▸ hst
        · by_cases h4 : i < Mpow * D.d
          · have hieq : i = Mpow * D.d - 1 := by omega
            rw [hW_m h2 h4 _, hW_v h1 h3 _]
            have hst := hwp ⟨L - 1, by omega⟩
            have hcs : (⟨i - (D.d + m - 1), by omega⟩ : Fin (L + 1)) =
                (⟨L - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp; omega)
            have hlast : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
            have hv0 : v.1 ⟨i + 1 - Mpow * D.d, by omega⟩ = b :=
              congrArg v.1 (Fin.ext (by dsimp; omega))
            rw [hcs, hv0]; rwa [hlast, hwpLast] at hst
          · rw [hW_v h2 h4 _, hW_v h1 h3 _]
            have := v.2.1 (i - Mpow * D.d) (by omega)
            exact (show (⟨i + 1 - Mpow * D.d, by omega⟩ : Fin (D.d + m)) =
                ⟨i - Mpow * D.d + 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ this
  have hW_cls (i : ℕ) (hi : i < Mpow * D.d + D.d + m) : D.cls (W ⟨i, hi⟩) = i % D.d := by
    induction i with
    | zero => rw [hW_u (Nat.add_pos_left hd_pos m) hi, u.2.2, Nat.zero_mod]
    | succ i ih =>
      have hst := D.cls_step (hW_step i hi)
      rw [ih (by omega)] at hst; rw [← hst, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let blkWalk : Fin (Mpow + 1) → D.Block m := fun k ↦
    ⟨fun j ↦ W ⟨k.1 * D.d + j.1, by
        have := Nat.mul_le_mul_right D.d (Nat.le_of_lt_succ k.2); have := j.2; omega⟩,
      fun j hj ↦ by
        simpa [Nat.add_assoc] using hW_step (k.1 * D.d + j) (by
          have := Nat.mul_le_mul_right D.d (Nat.le_of_lt_succ k.2); omega),
      by simpa using hW_cls (k.1 * D.d) (by
        have := Nat.mul_le_mul_right D.d (Nat.le_of_lt_succ k.2); omega)⟩
  have hblk0 : blkWalk 0 = u := by
    ext j; dsimp only [blkWalk]; simp [hW_u j.2]
  have hblkLast : blkWalk (Fin.last Mpow) = v := by
    ext j; dsimp only [blkWalk]; simp only [Fin.val_last]
    rw [hW_v (by omega) (by omega)]; exact congrArg v.1 (Fin.ext (by simp))
  refine pow_transitionMatrix_pos_of_isMarkovWord blkWalk (fun k j ↦ ?_) hblk0 hblkLast
  dsimp only [blkWalk, Fin.val_castSucc, Fin.val_succ]
  exact congrArg W (Fin.ext (by dsimp; ring))

/-- Flatten a sequence in `OneSidedMarkovSpace (D.TBlock m)` (`m ≥ 1`) to
`OneSidedMarkovSpace T`. -/
@[expose] def flatten (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (y : OneSidedMarkovSpace (D.TBlock m)) : OneSidedMarkovSpace T :=
  ⟨fun i ↦ (y.1 (i / D.d)).1
      ⟨i % D.d, lt_of_lt_of_le (Nat.mod_lt i D.hd_pos) (Nat.le_add_right _ _)⟩,
    fun i ↦ by
      have hd_pos := D.hd_pos
      dsimp only
      by_cases h : i % D.d + 1 < D.d
      · have hi : i + 1 = D.d * (i / D.d) + (i % D.d + 1) := by have := Nat.div_add_mod i D.d; omega
        have hd1 : (i + 1) / D.d = i / D.d := by
          rw [hi, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt h, add_zero]
        have hm1' : (i + 1) % D.d = i % D.d + 1 := by rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
        have h1 : (y.1 ((i + 1) / D.d)).1 ⟨(i + 1) % D.d, by omega⟩ =
            (y.1 (i / D.d)).1 ⟨i % D.d + 1, by omega⟩ := by
          rw [hd1]; exact congrArg (y.1 (i / D.d)).1 (Fin.ext hm1')
        rw [h1]; exact (y.1 (i / D.d)).2.1 (i % D.d) (by omega)
      · have hme : i % D.d = D.d - 1 := by have := Nat.mod_lt i hd_pos; omega
        have hi1 : i + 1 = (i / D.d + 1) * D.d := by
          have := Nat.div_add_mod' i D.d; rw [add_mul, one_mul]; omega
        have hd1 : (i + 1) / D.d = i / D.d + 1 := by rw [hi1, Nat.mul_div_cancel _ hd_pos]
        have hm0 : (i + 1) % D.d = 0 := by rw [hi1, Nat.mul_mod_left]
        have h0 : (y.1 (i / D.d)).1 ⟨i % D.d, by omega⟩ =
            (y.1 (i / D.d)).1 ⟨D.d - 1, by omega⟩ := congrArg (y.1 (i / D.d)).1 (Fin.ext hme)
        have h1 : (y.1 ((i + 1) / D.d)).1 ⟨(i + 1) % D.d, by omega⟩ =
            (y.1 (i / D.d)).1 ⟨D.d, by omega⟩ := by
          rw [hd1, show (⟨(i + 1) % D.d, _⟩ : Fin (D.d + m)) = ⟨0, by omega⟩ from Fin.ext hm0]
          simpa using (y.2 (i / D.d) ⟨0, hm1⟩).symm
        rw [h0, h1]
        simpa [show D.d - 1 + 1 = D.d by omega] using (y.1 (i / D.d)).2.1 (D.d - 1) (by omega)⟩

@[simp] lemma flatten_val_apply (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (y : OneSidedMarkovSpace (D.TBlock m)) (i : ℕ) :
    (D.flatten hm1 y).1 i =
      (y.1 (i / D.d)).1
        ⟨i % D.d, lt_of_lt_of_le (Nat.mod_lt i D.hd_pos) (Nat.le_add_right _ _)⟩ := rfl

lemma flatten_mem_phaseSet_zero (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (y : OneSidedMarkovSpace (D.TBlock m)) : D.flatten hm1 y ∈ D.phaseSet 0 := by
  simpa [phaseSet, flatten, Nat.zero_div, Nat.zero_mod] using (y.1 0).2.2

lemma flatten_block_coord (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (y : OneSidedMarkovSpace (D.TBlock m)) (q : ℕ) (j : Fin (D.d + m)) :
    (y.1 q).1 j = (D.flatten hm1 y).1 (q * D.d + j.1) := by
  have hd_pos := D.hd_pos
  dsimp only [flatten]
  by_cases hj : j.1 < D.d
  · have hdiv : (q * D.d + j.1) / D.d = q := by
      rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (q * D.d + j.1) % D.d = j.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv]; exact congrArg (y.1 q).1 (Fin.ext hmod.symm)
  · have hjlt : j.1 - D.d < m := by omega
    have hjlt_d : j.1 - D.d < D.d := by omega
    have hsum : q * D.d + j.1 = (q + 1) * D.d + (j.1 - D.d) := by rw [add_mul, one_mul]; omega
    have hdiv : (q * D.d + j.1) / D.d = q + 1 := by
      rw [hsum, mul_comm (q + 1) D.d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hjlt_d, add_zero]
    have hmod : (q * D.d + j.1) % D.d = j.1 - D.d := by
      rw [hsum, mul_comm (q + 1) D.d, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt_d]
    rw [hdiv]
    have hov := y.2 q ⟨j.1 - D.d, hjlt⟩
    refine (congrArg (y.1 q).1 (Fin.ext (by dsimp; omega))).trans (hov.trans ?_)
    exact congrArg (y.1 (q + 1)).1 (Fin.ext hmod.symm)

lemma injective_flatten (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d) :
    Function.Injective (D.flatten hm1) := by
  intro y₁ y₂ h; ext q j
  rw [D.flatten_block_coord hm1 hmd y₁ q j, D.flatten_block_coord hm1 hmd y₂ q j, h]

lemma flatten_shift (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (y : OneSidedMarkovSpace (D.TBlock m)) (k : ℕ) :
    (oneSidedMarkovShift T)^[k * D.d] (D.flatten hm1 y) =
      D.flatten hm1 ((oneSidedMarkovShift (D.TBlock m))^[k] y) := by
  ext i; rw [oneSidedMarkovShift_iterate_val_apply]
  dsimp only [flatten]
  rw [Nat.add_mul_div_right i k D.hd_pos, oneSidedMarkovShift_iterate_val_apply]
  exact congrArg (y.1 (i / D.d + k)).1 (Fin.ext (Nat.add_mul_mod_self_right i k D.d))

/-- Encode `x ∈ D.phaseSet 0` into `OneSidedMarkovSpace (D.TBlock m)`. -/
@[expose] def unflattenOn (D : CyclicDecomposition T a₀) (m : ℕ) (x : OneSidedMarkovSpace T)
    (hx : x ∈ D.phaseSet 0) : OneSidedMarkovSpace (D.TBlock m) :=
  ⟨fun q ↦ ⟨fun j ↦ x.1 (q * D.d + j.1),
      fun j _ ↦ by simpa [Nat.add_assoc] using x.2 (q * D.d + j),
      by
        have hcl := D.cls_shift_iterate x (q * D.d)
        rw [oneSidedMarkovShift_iterate_val_apply, zero_add, show D.cls (x.1 0) = 0 from hx,
          zero_add, Nat.mul_mod_left] at hcl
        simpa using hcl⟩,
    fun q j ↦ by dsimp only; exact congrArg x.1 (by ring)⟩

@[simp] lemma unflattenOn_val_apply (D : CyclicDecomposition T a₀) (m : ℕ)
    (x : OneSidedMarkovSpace T) (hx : x ∈ D.phaseSet 0) (q : ℕ) (j : Fin (D.d + m)) :
    ((D.unflattenOn m x hx).1 q).1 j = x.1 (q * D.d + j.1) := rfl

/-- Totalized inverse map `OneSidedMarkovSpace T → OneSidedMarkovSpace (D.TBlock m)`, equal to
`D.unflattenOn m` on `D.phaseSet 0` and constant at `D.unflattenOn m z hz` outside it. -/
@[expose] noncomputable def unflatten (D : CyclicDecomposition T a₀) (m : ℕ)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0) (x : OneSidedMarkovSpace T) :
    OneSidedMarkovSpace (D.TBlock m) := by
  classical exact if hx : x ∈ D.phaseSet 0 then D.unflattenOn m x hx else D.unflattenOn m z hz

lemma unflatten_of_mem (D : CyclicDecomposition T a₀) (m : ℕ) (z : OneSidedMarkovSpace T)
    (hz : z ∈ D.phaseSet 0) {x : OneSidedMarkovSpace T} (hx : x ∈ D.phaseSet 0) :
    D.unflatten m z hz x = D.unflattenOn m x hx := by
  classical exact dite_eq_left hx

lemma unflatten_of_notMem (D : CyclicDecomposition T a₀) (m : ℕ) (z : OneSidedMarkovSpace T)
    (hz : z ∈ D.phaseSet 0) {x : OneSidedMarkovSpace T} (hx : x ∉ D.phaseSet 0) :
    D.unflatten m z hz x = D.unflattenOn m z hz := by
  classical exact dite_eq_right hx

@[simp] lemma unflatten_flatten (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (hmd : m ≤ D.d) (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    (y : OneSidedMarkovSpace (D.TBlock m)) :
    D.unflatten m z hz (D.flatten hm1 y) = y := by
  rw [D.unflatten_of_mem m z hz (D.flatten_mem_phaseSet_zero hm1 y)]
  ext q j; exact (D.flatten_block_coord hm1 hmd y q j).symm

lemma flatten_unflatten (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0) {x : OneSidedMarkovSpace T}
    (hx : x ∈ D.phaseSet 0) : D.flatten hm1 (D.unflatten m z hz x) = x := by
  rw [D.unflatten_of_mem m z hz hx]
  ext i; dsimp only [flatten, unflattenOn]
  exact congrArg x.1 (by have := Nat.div_add_mod' i D.d; omega)

lemma unflatten_shift (D : CyclicDecomposition T a₀) {m : ℕ} (z : OneSidedMarkovSpace T)
    (hz : z ∈ D.phaseSet 0) {x : OneSidedMarkovSpace T} (hx : x ∈ D.phaseSet 0) :
    D.unflatten m z hz ((oneSidedMarkovShift T)^[D.d] x) =
      oneSidedMarkovShift (D.TBlock m) (D.unflatten m z hz x) := by
  have hx' : (oneSidedMarkovShift T)^[D.d] x ∈ D.phaseSet 0 := by
    change D.cls (((oneSidedMarkovShift T)^[D.d] x).1 0) = 0
    rw [D.cls_shift_iterate, show D.cls (x.1 0) = 0 from hx, zero_add, Nat.mod_self]
  rw [D.unflatten_of_mem m z hz hx', D.unflatten_of_mem m z hz hx]
  ext q j; simp only [unflattenOn, oneSidedMarkovShift_val_apply,
    oneSidedMarkovShift_iterate_val_apply]
  exact congrArg x.1 (by ring)

lemma measurable_flatten [MeasurableSpace ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) :
    Measurable (D.flatten hm1) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ ?_)
  exact ((measurable_pi_apply (⟨i % D.d, lt_of_lt_of_le (Nat.mod_lt i D.hd_pos)
    (Nat.le_add_right _ _)⟩ : Fin (D.d + m))).comp measurable_subtype_coe).comp
    (measurable_val_apply_oneSided (D.TBlock m) (i / D.d))

lemma measurable_unflatten [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) (m : ℕ) (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0) :
    Measurable (D.unflatten m z hz) := by
  classical
  have hcoord (q : ℕ) (j : Fin (D.d + m)) :
      Measurable (fun x : OneSidedMarkovSpace T ↦ ((D.unflatten m z hz x).1 q).1 j) := by
    have hfun : (fun x : OneSidedMarkovSpace T ↦ ((D.unflatten m z hz x).1 q).1 j) =
        fun x ↦ if x ∈ D.phaseSet 0 then x.1 (q * D.d + j.1) else z.1 (q * D.d + j.1) := by
      ext x; by_cases hx : x ∈ D.phaseSet 0
      · rw [D.unflatten_of_mem m z hz hx, ite_eq_left hx, D.unflattenOn_val_apply]
      · rw [D.unflatten_of_notMem m z hz hx, ite_eq_right hx, D.unflattenOn_val_apply]
    rw [hfun]
    exact Measurable.ite (D.measurableSet_phaseSet 0)
      (measurable_val_apply_oneSided T (q * D.d + j.1)) measurable_const
  exact Measurable.subtype_mk (measurable_pi_iff.mpr fun q ↦
    Measurable.subtype_mk (measurable_pi_iff.mpr fun j ↦ hcoord q j))

/-- Preimage of any length-`(n * D.d + m)` cylinder in `T` (`n ≥ 1`) under `D.flatten` is either
empty or a single length-`n` cylinder in `D.TBlock m`. -/
lemma preimage_flatten_cylinder (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (hmd : m ≤ D.d) {n : ℕ} (hn : 1 ≤ n) (w : Fin (n * D.d + m) → ι) :
    ∃ S : Finset (Fin n → D.Block m),
      D.flatten hm1 ⁻¹' oneSidedCylinder T w = ⋃ W ∈ S, oneSidedCylinder (D.TBlock m) W := by
  classical
  by_cases hne : (D.flatten hm1 ⁻¹' oneSidedCylinder T w).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    refine ⟨{fun q : Fin n ↦ y₀.1 q.1}, ?_⟩
    ext y; simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, Set.mem_preimage,
      mem_oneSidedCylinder_iff]
    refine ⟨fun hy q ↦ Subtype.ext (funext fun j ↦ ?_), fun hy k ↦ ?_⟩
    · have hlt : q.1 * D.d + j.1 < n * D.d + m := by
        have hq : (q.1 + 1) * D.d ≤ n * D.d := Nat.mul_le_mul_right D.d q.2
        rw [Nat.succ_mul] at hq; have := j.2; omega
      rw [D.flatten_block_coord hm1 hmd y q.1 j, D.flatten_block_coord hm1 hmd y₀ q.1 j]
      exact (hy ⟨q.1 * D.d + j.1, hlt⟩).trans (hy₀ ⟨q.1 * D.d + j.1, hlt⟩).symm
    · by_cases hkd : k.1 < n * D.d
      · have hq : k.1 / D.d < n := Nat.div_lt_of_lt_mul (mul_comm n D.d ▸ hkd)
        dsimp only [flatten]; rw [hy ⟨k.1 / D.d, hq⟩]; exact hy₀ k
      · have hlast : n - 1 < n := by omega
        have hjlt : k.1 - (n - 1) * D.d < D.d + m := by
          have : n * D.d = (n - 1) * D.d + D.d := by
            conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [Nat.succ_mul]
          omega
        have hk_eq : (n - 1) * D.d + (k.1 - (n - 1) * D.d) = k.1 := by
          have : (n - 1) * D.d ≤ n * D.d := Nat.mul_le_mul_right D.d (by omega)
          omega
        have h1 := D.flatten_block_coord hm1 hmd y (n - 1) ⟨k.1 - (n - 1) * D.d, hjlt⟩
        have h2 := D.flatten_block_coord hm1 hmd y₀ (n - 1) ⟨k.1 - (n - 1) * D.d, hjlt⟩
        dsimp only at h1 h2; rw [hk_eq] at h1 h2
        rw [← h1, hy ⟨n - 1, hlast⟩, h2]; exact hy₀ k
  · exact ⟨∅, by rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp⟩

/-- Induced block potential `ψ_block(y) = S_d ψ(flatten y)`. -/
@[expose] def blockPotential (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (ψ : OneSidedMarkovSpace T → ℝ) (y : OneSidedMarkovSpace (D.TBlock m)) : ℝ :=
  birkhoffSum (oneSidedMarkovShift T) ψ D.d (D.flatten hm1 y)

lemma blockPotential_def (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (ψ : OneSidedMarkovSpace T → ℝ) (y : OneSidedMarkovSpace (D.TBlock m)) :
    D.blockPotential hm1 ψ y =
      birkhoffSum (oneSidedMarkovShift T) ψ D.d (D.flatten hm1 y) := rfl

@[simp] lemma blockPotential_apply (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (ψ : OneSidedMarkovSpace T → ℝ) (y : OneSidedMarkovSpace (D.TBlock m)) :
    D.blockPotential hm1 ψ y =
      birkhoffSum (oneSidedMarkovShift T) ψ D.d (D.flatten hm1 y) := rfl

lemma birkhoffSum_blockPotential (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (y : OneSidedMarkovSpace (D.TBlock m)) :
    birkhoffSum (oneSidedMarkovShift (D.TBlock m)) (D.blockPotential hm1 ψ) n y =
      birkhoffSum (oneSidedMarkovShift T) ψ (n * D.d) (D.flatten hm1 y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, birkhoffSum_succ_apply, birkhoffSum_add_right_apply, ih]
    congr 1; dsimp only [blockPotential]; rw [D.flatten_shift hm1 y n]

lemma isOneSidedHolder_blockPotential (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m)
    {ρ : ℝ} (hρ0 : 0 < ρ) {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    IsOneSidedHolder ρ (D.blockPotential hm1 ψ) := by
  have hMψ : ∀ x, |ψ x| ≤ oneSidedSupNorm ψ := abs_apply_le_oneSidedSupNorm hψ
  let Mψ := oneSidedSupNorm ψ; let Cψ := oneSidedHolderSeminorm ρ ψ
  have hbd (y : OneSidedMarkovSpace (D.TBlock m)) :
      |D.blockPotential hm1 ψ y| ≤ (D.d : ℝ) * Mψ := by
    dsimp only [blockPotential]; rw [birkhoffSum]
    calc |∑ j ∈ Finset.range D.d, ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y))|
        ≤ ∑ j ∈ Finset.range D.d, |ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range D.d, Mψ := Finset.sum_le_sum fun _ _ ↦ hMψ _
      _ = (D.d : ℝ) * Mψ := by simp [nsmul_eq_mul]
  let B : ℝ := max (2 * (D.d : ℝ) * Mψ) ((D.d : ℝ) * Cψ)
  have hB0 : 0 ≤ B :=
    le_max_of_le_right (mul_nonneg (Nat.cast_nonneg D.d) (oneSidedHolderSeminorm_nonneg hρ0 ψ))
  have hpair (n : ℕ) (y₁ y₂ : OneSidedMarkovSpace (D.TBlock m))
      (hag : OneSidedAgreesUpTo n y₁ y₂) :
      |D.blockPotential hm1 ψ y₁ - D.blockPotential hm1 ψ y₂| ≤ B * ρ ^ n := by
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      linarith [abs_sub (D.blockPotential hm1 ψ y₁) (D.blockPotential hm1 ψ y₂),
        hbd y₁, hbd y₂, le_max_left (2 * (D.d : ℝ) * Mψ) ((D.d : ℝ) * Cψ)]
    | succ k =>
      dsimp only [blockPotential]; rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
      have hterm (j : ℕ) (hj : j ∈ Finset.range D.d) :
          |ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y₁)) -
            ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y₂))| ≤ Cψ * ρ ^ (k + 1) := by
        have hjd : j < D.d := Finset.mem_range.mp hj
        refine abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ fun s hs ↦ ?_
        rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
        have hlt : s + j < (k + 1) * D.d := by
          have : (k + 1) * D.d = k * D.d + D.d := by ring
          have : s ≤ k := by omega
          have : s * 1 ≤ k * D.d := by nlinarith [D.hd_pos]
          nlinarith
        have hdiv : (s + j) / D.d < k + 1 := Nat.div_lt_of_lt_mul (mul_comm (k + 1) D.d ▸ hlt)
        dsimp only [flatten]; rw [hag ((s + j) / D.d) hdiv]
      calc |∑ j ∈ Finset.range D.d, (ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y₁)) -
              ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y₂)))|
          ≤ ∑ j ∈ Finset.range D.d, |ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y₁)) -
              ψ ((oneSidedMarkovShift T)^[j] (D.flatten hm1 y₂))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range D.d, (Cψ * ρ ^ (k + 1)) := Finset.sum_le_sum hterm
        _ = ((D.d : ℝ) * Cψ) * ρ ^ (k + 1) := by simp [nsmul_eq_mul, mul_assoc]
        _ ≤ B * ρ ^ (k + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le _)
  refine ⟨hρ0, ⟨(D.d : ℝ) * Mψ, by rintro _ ⟨y, rfl⟩; exact hbd y⟩, ⟨B, ?_⟩⟩
  rintro _ ⟨n, rfl⟩; rw [div_le_iff₀ (pow_pos hρ0 n)]
  exact Real.sSup_le (fun _ ⟨y₁, y₂, hag, hr⟩ ↦ hr ▸ hpair n y₁ y₂ hag)
    (mul_nonneg hB0 (pow_nonneg hρ0.le n))

/-- Induced probability measure `ν = ((d : ℝ≥0∞) • μ.restrict C₀).map unflatten` on
`OneSidedMarkovSpace (D.TBlock m)`. -/
@[expose] noncomputable def blockMeasure [MeasurableSpace ι]
    (D : CyclicDecomposition T a₀) (m : ℕ) (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    (μ : Measure (OneSidedMarkovSpace T)) :
    Measure (OneSidedMarkovSpace (D.TBlock m)) :=
  Measure.map (D.unflatten m z hz) ((D.d : ℝ≥0∞) • μ.restrict (D.phaseSet 0))

lemma blockMeasure_def [MeasurableSpace ι]
    (D : CyclicDecomposition T a₀) (m : ℕ) (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    (μ : Measure (OneSidedMarkovSpace T)) :
    D.blockMeasure m z hz μ =
      Measure.map (D.unflatten m z hz) ((D.d : ℝ≥0∞) • μ.restrict (D.phaseSet 0)) := rfl

lemma blockMeasure_apply [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    (μ : Measure (OneSidedMarkovSpace T))
    {A : Set (OneSidedMarkovSpace (D.TBlock m))} (hA : MeasurableSet A) :
    D.blockMeasure m z hz μ A = (D.d : ℝ≥0∞) * μ (D.flatten hm1 '' A) := by
  rw [blockMeasure, Measure.map_apply (D.measurable_unflatten m z hz) hA,
    smul_apply, smul_eq_mul, Measure.restrict_apply' (D.measurableSet_phaseSet 0)]
  congr 2; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨hxA, hx0⟩ ↦ ⟨D.unflatten m z hz x, hxA, D.flatten_unflatten hm1 z hz hx0⟩, ?_⟩
  rintro ⟨y, hyA, rfl⟩
  exact ⟨by rwa [D.unflatten_flatten hm1 hmd z hz y], D.flatten_mem_phaseSet_zero hm1 y⟩

lemma blockMeasure_preimage_flatten [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    (μ : Measure (OneSidedMarkovSpace T))
    {H : Set (OneSidedMarkovSpace T)} (hH : MeasurableSet H) (hH0 : H ⊆ D.phaseSet 0) :
    D.blockMeasure m z hz μ (D.flatten hm1 ⁻¹' H) = (D.d : ℝ≥0∞) * μ H ∧
      (D.blockMeasure m z hz μ).real (D.flatten hm1 ⁻¹' H) = (D.d : ℝ) * μ.real H := by
  have himg : D.flatten hm1 '' (D.flatten hm1 ⁻¹' H) = H := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨D.unflatten m z hz x,
      by rwa [D.flatten_unflatten hm1 z hz (hH0 hx)], D.flatten_unflatten hm1 z hz (hH0 hx)⟩⟩
  have hm : D.blockMeasure m z hz μ (D.flatten hm1 ⁻¹' H) = (D.d : ℝ≥0∞) * μ H := by
    rw [D.blockMeasure_apply hm1 hmd z hz μ (hH.preimage (D.measurable_flatten hm1)), himg]
  exact ⟨hm, by rw [Measure.real, Measure.real, hm, ENNReal.toReal_mul, ENNReal.toReal_natCast]⟩

lemma isProbabilityMeasure_blockMeasure [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    IsProbabilityMeasure (D.blockMeasure m z hz μ) := by
  refine ⟨?_⟩
  have huniv : (univ : Set (OneSidedMarkovSpace (D.TBlock m))) =
      D.flatten hm1 ⁻¹' D.phaseSet 0 := by ext y; simp [D.flatten_mem_phaseSet_zero hm1 y]
  rw [huniv, (D.blockMeasure_preimage_flatten hm1 hmd z hz μ (D.measurableSet_phaseSet 0)
    Subset.rfl).1, (D.phaseSet_zero_measure hmp).1,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr D.hd_pos.ne') (ENNReal.natCast_ne_top _)]

/-- `D.blockMeasure` is a one-sided Gibbs measure on `OneSidedMarkovSpace (D.TBlock m)` for
`D.blockPotential hm1 ψ` and pressure `(D.d : ℝ) * P`. -/
theorem isOneSidedGibbsMeasure_blockMeasure [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    {ψ : OneSidedMarkovSpace T → ℝ} {ρ : ℝ} (hψ : IsOneSidedHolder ρ ψ) {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} (hμ : IsOneSidedGibbsMeasure T ψ P μ) :
    IsOneSidedGibbsMeasure (D.TBlock m) (D.blockPotential hm1 ψ) ((D.d : ℝ) * P)
      (D.blockMeasure m z hz μ) := by
  have hprob_μ := hμ.1; have hmp_μ := hμ.2.1
  have hprob_ν := D.isProbabilityMeasure_blockMeasure hm1 hmd z hz hmp_μ
  have hmp_ν : MeasurePreserving (oneSidedMarkovShift (D.TBlock m))
      (D.blockMeasure m z hz μ) (D.blockMeasure m z hz μ) := by
    refine ⟨measurable_oneSidedMarkovShift _, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (measurable_oneSidedMarkovShift _) hA,
      D.blockMeasure_apply hm1 hmd z hz μ (hA.preimage (measurable_oneSidedMarkovShift _)),
      D.blockMeasure_apply hm1 hmd z hz μ hA]
    congr 1
    have hpre : D.flatten hm1 '' (oneSidedMarkovShift (D.TBlock m) ⁻¹' A) =
        (oneSidedMarkovShift T)^[D.d] ⁻¹' (D.flatten hm1 '' A) ∩ D.phaseSet 0 := by
      ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hyA, rfl⟩
        refine ⟨⟨oneSidedMarkovShift (D.TBlock m) y, hyA, ?_⟩, D.flatten_mem_phaseSet_zero hm1 y⟩
        simpa using (D.flatten_shift hm1 y 1).symm
      · rintro ⟨⟨y', hy'A, hxy'⟩, hx0⟩
        refine ⟨D.unflatten m z hz x, ?_, D.flatten_unflatten hm1 z hz hx0⟩
        have hsh := D.unflatten_shift (m := m) z hz hx0
        rw [← hxy', D.unflatten_flatten hm1 hmd z hz y'] at hsh
        exact hsh ▸ hy'A
    have hsub : (oneSidedMarkovShift T)^[D.d] ⁻¹' (D.flatten hm1 '' A) ⊆ D.phaseSet 0 := by
      rintro x ⟨y', _, hxy'⟩
      have h0 : D.cls (((oneSidedMarkovShift T)^[D.d] x).1 0) = 0 := by
        rw [← hxy']; exact D.flatten_mem_phaseSet_zero hm1 y'
      rw [D.cls_shift_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt (D.cls_lt _)] at h0; exact h0
    rw [hpre, Set.inter_eq_left.mpr hsub]
    have himg_eq : D.flatten hm1 '' A = D.unflatten m z hz ⁻¹' A ∩ D.phaseSet 0 := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨by rw [← hxy, D.unflatten_flatten hm1 hmd z hz y]; exact hy,
          hxy ▸ D.flatten_mem_phaseSet_zero hm1 y⟩,
        fun ⟨hxA, hx0⟩ ↦ ⟨D.unflatten m z hz x, hxA, D.flatten_unflatten hm1 z hz hx0⟩⟩
    have hm_img : MeasurableSet (D.flatten hm1 '' A) := by
      rw [himg_eq]
      exact (hA.preimage (D.measurable_unflatten m z hz)).inter (D.measurableSet_phaseSet 0)
    exact (hmp_μ.iterate D.d).measure_preimage hm_img.nullMeasurableSet
  obtain ⟨c₁, hc₁, c₂, hc₂, hgb⟩ := hμ.exists_pos_mul_bounds
  have hMψ : ∀ x, |ψ x| ≤ oneSidedSupNorm ψ := abs_apply_le_oneSidedSupNorm hψ
  let B : ℝ := (m : ℝ) * (|P| + oneSidedSupNorm ψ)
  refine ⟨hprob_ν, hmp_ν, (D.d : ℝ) * c₁ * Real.exp (-B), by
      have : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.hd_pos; positivity,
    (D.d : ℝ) * c₂ * Real.exp B, by
      have : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.hd_pos; positivity,
    fun n hn y ↦ ?_⟩
  let x : OneSidedMarkovSpace T := D.flatten hm1 y
  have hcyl : oneSidedCylinder (D.TBlock m) (fun q : Fin n ↦ y.1 q.1) =
      D.flatten hm1 ⁻¹' oneSidedCylinder T (fun k : Fin (n * D.d + m) ↦ x.1 k.1) := by
    ext y'; simp only [mem_oneSidedCylinder_iff, Set.mem_preimage]
    refine ⟨fun hy' k ↦ ?_, fun hy' q ↦ Subtype.ext (funext fun j ↦ ?_)⟩
    · by_cases hkd : k.1 < n * D.d
      · have hq : k.1 / D.d < n := Nat.div_lt_of_lt_mul (mul_comm n D.d ▸ hkd)
        dsimp only [flatten, x]; rw [hy' ⟨k.1 / D.d, hq⟩]
      · have hlast : n - 1 < n := by omega
        have hjlt : k.1 - (n - 1) * D.d < D.d + m := by
          have : n * D.d = (n - 1) * D.d + D.d := by
            conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [Nat.succ_mul]
          omega
        have hk_eq : (n - 1) * D.d + (k.1 - (n - 1) * D.d) = k.1 := by
          have : (n - 1) * D.d ≤ n * D.d := Nat.mul_le_mul_right D.d (by omega)
          omega
        have h1 := D.flatten_block_coord hm1 hmd y' (n - 1) ⟨k.1 - (n - 1) * D.d, hjlt⟩
        have h2 := D.flatten_block_coord hm1 hmd y (n - 1) ⟨k.1 - (n - 1) * D.d, hjlt⟩
        dsimp only at h1 h2; rw [hk_eq] at h1 h2
        rw [← h1, hy' ⟨n - 1, hlast⟩, h2]
    · have hlt : q.1 * D.d + j.1 < n * D.d + m := by
        have hq : (q.1 + 1) * D.d ≤ n * D.d := Nat.mul_le_mul_right D.d q.2
        rw [Nat.succ_mul] at hq; have := j.2; omega
      rw [D.flatten_block_coord hm1 hmd y' q.1 j, D.flatten_block_coord hm1 hmd y q.1 j]
      exact hy' ⟨q.1 * D.d + j.1, hlt⟩
  have hsub0 : oneSidedCylinder T (fun k : Fin (n * D.d + m) ↦ x.1 k.1) ⊆ D.phaseSet 0 := by
    intro x' hx'; have h0 := hx' ⟨0, by omega⟩
    change D.cls (x'.1 0) = 0; rw [h0]; exact D.flatten_mem_phaseSet_zero hm1 y
  have hν_cyl : (D.blockMeasure m z hz μ).real
      (oneSidedCylinder (D.TBlock m) (fun q : Fin n ↦ y.1 q.1)) =
      (D.d : ℝ) * μ.real (oneSidedCylinder T (fun k : Fin (n * D.d + m) ↦ x.1 k.1)) := by
    rw [hcyl]
    exact (D.blockMeasure_preimage_flatten hm1 hmd z hz μ (measurableSet_oneSidedCylinder T _)
      hsub0).2
  have hrem_abs : |-P * (m : ℝ) +
      birkhoffSum (oneSidedMarkovShift T) ψ m ((oneSidedMarkovShift T)^[n * D.d] x)| ≤ B := by
    have hbs : |birkhoffSum (oneSidedMarkovShift T) ψ m ((oneSidedMarkovShift T)^[n * D.d] x)| ≤
        (m : ℝ) * oneSidedSupNorm ψ := by
      rw [birkhoffSum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun _ _ ↦ hMψ _).trans_eq (by simp [nsmul_eq_mul]))
    have hPm : |-P * (m : ℝ)| = |P| * (m : ℝ) := by
      rw [abs_mul, abs_neg, show |(m : ℝ)| = m from abs_of_nonneg (Nat.cast_nonneg m)]
    calc |-P * (m : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ m
            ((oneSidedMarkovShift T)^[n * D.d] x)|
        ≤ |-P * (m : ℝ)| + |birkhoffSum (oneSidedMarkovShift T) ψ m
            ((oneSidedMarkovShift T)^[n * D.d] x)| := abs_add_le _ _
      _ ≤ |P| * (m : ℝ) + (m : ℝ) * oneSidedSupNorm ψ := by linarith
      _ = B := by dsimp [B]; ring
  set E_base : ℝ := Real.exp (-((D.d : ℝ) * P) * (n : ℝ) +
    birkhoffSum (oneSidedMarkovShift (D.TBlock m)) (D.blockPotential hm1 ψ) n y)
  set rem : ℝ := -P * (m : ℝ) +
    birkhoffSum (oneSidedMarkovShift T) ψ m ((oneSidedMarkovShift T)^[n * D.d] x)
  have hexp_split : Real.exp (-P * ((n * D.d + m : ℕ) : ℝ) +
      birkhoffSum (oneSidedMarkovShift T) ψ (n * D.d + m) x) = E_base * Real.exp rem := by
    dsimp only [E_base, rem]
    rw [D.birkhoffSum_blockPotential hm1 ψ n y, birkhoffSum_add_right_apply, ← Real.exp_add]
    congr 1; push_cast; ring
  have hb_x := hgb (n * D.d + m) x
  rw [hexp_split] at hb_x
  have hd_nn : (0 : ℝ) ≤ D.d := Nat.cast_nonneg D.d
  rw [hν_cyl, le_div_iff₀ (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  refine ⟨?_, ?_⟩
  · have hlo : Real.exp (-B) ≤ Real.exp rem := Real.exp_le_exp.mpr (neg_le_of_abs_le hrem_abs)
    calc (D.d : ℝ) * c₁ * Real.exp (-B) * E_base
        ≤ (D.d : ℝ) * (c₁ * (E_base * Real.exp rem)) := by
          have : 0 ≤ (D.d : ℝ) * c₁ * E_base :=
            mul_nonneg (mul_nonneg hd_nn hc₁.le) (Real.exp_pos _).le
          nlinarith
      _ ≤ (D.d : ℝ) * μ.real (oneSidedCylinder T (fun k : Fin (n * D.d + m) ↦ x.1 k.1)) :=
          mul_le_mul_of_nonneg_left hb_x.1 hd_nn
  · have hhi : Real.exp rem ≤ Real.exp B := Real.exp_le_exp.mpr (le_of_abs_le hrem_abs)
    calc (D.d : ℝ) * μ.real (oneSidedCylinder T (fun k : Fin (n * D.d + m) ↦ x.1 k.1))
        ≤ (D.d : ℝ) * (c₂ * (E_base * Real.exp rem)) := mul_le_mul_of_nonneg_left hb_x.2 hd_nn
      _ ≤ (D.d : ℝ) * c₂ * Real.exp B * E_base := by
          have : 0 ≤ (D.d : ℝ) * c₂ * E_base :=
            mul_nonneg (mul_nonneg hd_nn hc₂.le) (Real.exp_pos _).le
          nlinarith

/-- Minimal period and escape-rate factor invariance under `D.unflatten`. -/
theorem minimalPeriod_and_escapeRateFactor_block (D : CyclicDecomposition T a₀) {m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m ≤ D.d) (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ) :
    Function.minimalPeriod (oneSidedMarkovShift T) z =
        Function.minimalPeriod (oneSidedMarkovShift (D.TBlock m)) (D.unflatten m z hz z) * D.d ∧
      escapeRateFactor (D.TBlock m) (D.blockPotential hm1 ψ) ((D.d : ℝ) * P)
        (D.unflatten m z hz z) = escapeRateFactor T ψ P z := by
  set zB := D.unflatten m z hz z
  have hfz : D.flatten hm1 zB = z := D.flatten_unflatten hm1 z hz hz
  have hd_dvd_per {p : ℕ} (hp : Function.IsPeriodicPt (oneSidedMarkovShift T) p z) :
      D.d ∣ p := by
    have hcl := D.cls_shift_iterate z p
    rw [hp.eq, show D.cls (z.1 0) = 0 from hz, zero_add] at hcl
    exact Nat.dvd_of_mod_eq_zero hcl.symm
  have hper_iff (q : ℕ) :
      Function.IsPeriodicPt (oneSidedMarkovShift (D.TBlock m)) q zB ↔
        Function.IsPeriodicPt (oneSidedMarkovShift T) (q * D.d) z := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt]
    refine ⟨fun h ↦ by rw [← hfz, D.flatten_shift hm1 zB q, h], fun h ↦ ?_⟩
    apply D.injective_flatten hm1 hmd
    rw [← D.flatten_shift hm1 zB q, hfz, h]
  by_cases hz_per : z ∈ Function.periodicPts (oneSidedMarkovShift T)
  · set p := Function.minimalPeriod (oneSidedMarkovShift T) z
    have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hz_per
    have hp_per : Function.IsPeriodicPt (oneSidedMarkovShift T) p z :=
      Function.isPeriodicPt_minimalPeriod _ z
    obtain ⟨q, hqp⟩ := hd_dvd_per hp_per
    rw [mul_comm] at hqp
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hqp; omega
    have hzB_per_q : Function.IsPeriodicPt (oneSidedMarkovShift (D.TBlock m)) q zB :=
      (hper_iff q).mpr (hqp ▸ hp_per)
    have hminB : Function.minimalPeriod (oneSidedMarkovShift (D.TBlock m)) zB = q := by
      refine le_antisymm (hzB_per_q.minimalPeriod_le hq_pos) ?_
      have hzB_pos : 0 < Function.minimalPeriod (oneSidedMarkovShift (D.TBlock m)) zB :=
        hzB_per_q.minimalPeriod_pos hq_pos
      have hperB := Function.isPeriodicPt_minimalPeriod (oneSidedMarkovShift (D.TBlock m)) zB
      have hp_le : p ≤ Function.minimalPeriod (oneSidedMarkovShift (D.TBlock m)) zB * D.d :=
        ((hper_iff _).mp hperB).minimalPeriod_le (Nat.mul_pos hzB_pos D.hd_pos)
      rw [hqp] at hp_le
      exact Nat.le_of_mul_le_mul_right hp_le D.hd_pos
    refine ⟨by rw [hminB, hqp], ?_⟩
    rw [escapeRateFactor_of_minimalPeriod_eq _ _ hq_pos hminB,
      escapeRateFactor_of_minimalPeriod_eq _ _ hp_pos rfl,
      D.birkhoffSum_blockPotential hm1 ψ q zB, hfz, hqp, Nat.cast_mul, mul_assoc]
  · have hzB_nper : zB ∉ Function.periodicPts (oneSidedMarkovShift (D.TBlock m)) := by
      rintro ⟨q, hq_pos, hq_per⟩
      exact hz_per ⟨q * D.d, Nat.mul_pos hq_pos D.hd_pos, (hper_iff q).mp hq_per⟩
    rw [Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hz_per,
      Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hzB_nper, zero_mul]
    exact ⟨rfl, by rw [escapeRateFactor_of_notMem_periodicPts _ _ hzB_nper,
      escapeRateFactor_of_notMem_periodicPts _ _ hz_per]⟩

end CyclicDecomposition

end Dynamics
