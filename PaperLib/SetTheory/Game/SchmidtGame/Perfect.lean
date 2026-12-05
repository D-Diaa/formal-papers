module

public import PaperLib.SetTheory.Game.SchmidtGame.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Perfect Null Nowhere-Dense Subsets in Schmidt's Game

Whenever Alice's contraction parameter lies above the threshold `2 - 1 / β`, Bob can repeatedly
push plays flush-left or flush-right inside Alice's moves for a fixed number `M ≥ 1` of rounds
until the two branches are strictly separated by a positive gap. Iterating this binary splitting
against any winning strategy for Alice produces a nonempty compact perfect subset `P` homeomorphic
to Cantor space `ℕ → Bool` inside the target set `T` that has Lebesgue measure zero and is nowhere
dense in `ℝ`. Symmetrically, when `2 - 1 / α < β`, Alice can split any winning strategy for Bob to
construct a nonempty compact perfect Lebesgue-null nowhere-dense subset `P ⊆ Tᶜ` homeomorphic to
`ℕ → Bool`.

## Main results
- `exists_flushPush_bounds_of_isLegalAliceStrategyFrom`,
  `exists_flushPush_split_of_isLegalAliceStrategyFrom`,
  `exists_flushPush_bounds_of_isLegalBobStrategy`,
  `exists_flushPush_split_of_isLegalBobStrategy`: `m`-step and separated `M`-step flush-push gap
  amplification for legal Alice and Bob strategies.
- `exists_cantor_null_nowhereDense_subset_of_isWinningFrom`,
  `exists_perfect_measure_zero_isNowhereDense_subset_of_isWinningFrom`,
  `exists_perfect_measure_zero_isNowhereDense_subset_of_isWinning`: nonempty compact perfect,
  Cantor-homeomorphic, Lebesgue-null, nowhere-dense subsets inside winning sets for
  `2 - 1 / β < α`.
- `exists_cantor_null_nowhereDense_subset_compl_of_isWinningBobStrategy`,
  `exists_perfect_measure_zero_isNowhereDense_subset_compl_of_isLosing`: nonempty compact perfect,
  Cantor-homeomorphic, Lebesgue-null, nowhere-dense subsets outside losing sets for
  `2 - 1 / α < β`.
- `not_isWinningFrom_of_countable`, `not_isWinning_of_countable`,
  `not_isLosing_of_countable_compl`, `not_isAlphaWinning_of_countable`,
  `not_isWinning_range_ratCast`, `not_isAlphaWinning_range_ratCast`,
  `not_isLosing_compl_singleton`: countable/co-countable obstructions and concrete witnesses.

## References
- W. M. Schmidt, *On Badly Approximable Numbers and Certain Games*,
  Trans. Amer. Math. Soc. 123 (1966), 178–199, doi:10.1090/s0002-9947-1966-0195595-4.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0087376.
- L. Fishman, *Schmidt's game on fractals*, Israel J. Math. 171 (2009), 77–92,
  doi:10.1007/s11856-009-0041-x.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4.
-/

public section

namespace PaperLib.SchmidtGame

open scoped Topology ENNReal

/-! ### Internal flush-push primitives, telescoping, and Cantor scheme -/

section PrivateHelpers

private def snocI {n : ℕ} (f : Fin n → Interval) (x : Interval) : Fin (n + 1) → Interval :=
  fun i ↦ if h : i.val < n then f ⟨i.val, h⟩ else x

private lemma snocI_of_lt {n : ℕ} (f : Fin n → Interval) (x : Interval)
    (i : Fin (n + 1)) (hi : i.val < n) : snocI f x i = f ⟨i.val, hi⟩ := by
  simp only [snocI, hi, ↓reduceDIte]

private lemma snocI_castSucc {n : ℕ} (f : Fin n → Interval) (x : Interval) (i : Fin n) :
    snocI f x i.castSucc = f i := snocI_of_lt f x i.castSucc i.isLt

private lemma snocI_last {n : ℕ} (f : Fin n → Interval) (x : Interval) :
    snocI f x (Fin.last n) = x := by
  simp only [snocI, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private def flushMove : Bool → ℝ → Interval → Interval
  | false, r, I => ⟨I.left, I.left + r * I.length⟩
  | true, r, I => ⟨I.right - r * I.length, I.right⟩

private lemma length_flushMove (side : Bool) (r : ℝ) (I : Interval) :
    (flushMove side r I).length = r * I.length := by
  cases side <;> (rw [Interval.length_def]; dsimp only [flushMove]; ring)

private lemma isLegalMove_flushMove (side : Bool) {r : ℝ} {I : Interval}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hI : IsPosInterval I) : IsLegalMove r I (flushMove side r I) := by
  rw [isLegalMove_iff, isPosInterval_iff, length_flushMove]
  have hpos : 0 < r * I.length := mul_pos hr0 hI.length_pos
  have hle : r * I.length ≤ I.length := mul_le_of_le_one_left hI.length_nonneg hr1
  have hdef : I.length = I.right - I.left := Interval.length_def I
  refine ⟨hpos, ?_, rfl⟩
  rw [Interval.toSet_subset_toSet_iff_of_length_nonneg (by rw [length_flushMove]; exact hpos.le)]
  cases side <;> dsimp only [flushMove] <;> exact ⟨by linarith, by linarith⟩

private lemma telescope_sub_le {q c : ℝ} (hq : q ≠ 1) {x : ℕ → ℝ}
    (hstep : ∀ k, x (k + 1) ≤ x k - c * q ^ k) : ∀ m : ℕ, x m ≤ x 0 - c * ((1 - q ^ m) / (1 - q))
  | 0 => by simp
  | m + 1 => by
    have ih := telescope_sub_le hq hstep m
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
    calc x (m + 1) ≤ x m - c * q ^ m := hstep m
      _ ≤ x 0 - c * ((1 - q ^ m) / (1 - q)) - c * q ^ m := by linarith
      _ = x 0 - c * ((1 - q ^ (m + 1)) / (1 - q)) := by field_simp [h1q]; ring

private lemma flushPush_gap_pair {q γ : ℝ} (hq : q ≠ 1) {I₀ : Interval} (IL IR : ℕ → Interval)
    (hL0 : IL 0 = I₀) (hR0 : IR 0 = I₀) (hlenL : ∀ k, (IL k).length = q ^ k * I₀.length)
    (hlenR : ∀ k, (IR k).length = q ^ k * I₀.length) (hposL : ∀ k, 0 ≤ (IL k).length)
    (hposR : ∀ k, 0 ≤ (IR k).length)
    (hsubL : ∀ k, (IL (k + 1)).toSet ⊆ (flushMove false γ (IL k)).toSet)
    (hsubR : ∀ k, (IR (k + 1)).toSet ⊆ (flushMove true γ (IR k)).toSet) (m : ℕ) :
    (IL m).right ≤ I₀.right - I₀.length * ((1 - γ) * (1 - q ^ m) / (1 - q)) ∧
    I₀.left + I₀.length * ((1 - γ) * (1 - q ^ m) / (1 - q)) ≤ (IR m).left ∧
    I₀.length * (-1 + 2 * (1 - γ) * (1 - q ^ m) / (1 - q)) ≤ (IR m).left - (IL m).right := by
  have hLs : ∀ k, (IL (k + 1)).right ≤ (IL k).right - ((1 - γ) * I₀.length) * q ^ k := fun k ↦ by
    have h := ((Interval.toSet_subset_toSet_iff_of_length_nonneg (hposL (k + 1))).mp (hsubL k)).2
    have hd : (IL k).length = (IL k).right - (IL k).left := Interval.length_def _
    have hstep : (IL (k + 1)).right ≤ (IL k).right - (1 - γ) * (IL k).length := by
      dsimp only [flushMove] at h
      linarith [show γ * (IL k).length = (IL k).length - (1 - γ) * (IL k).length by ring]
    rw [hlenL k] at hstep
    linarith [show (1 - γ) * (q ^ k * I₀.length) = ((1 - γ) * I₀.length) * q ^ k by ring]
  have hRs : ∀ k, -(IR (k + 1)).left ≤ -(IR k).left - ((1 - γ) * I₀.length) * q ^ k := fun k ↦ by
    have h := ((Interval.toSet_subset_toSet_iff_of_length_nonneg (hposR (k + 1))).mp (hsubR k)).1
    have hd : (IR k).length = (IR k).right - (IR k).left := Interval.length_def _
    have hstep : (IR k).left + (1 - γ) * (IR k).length ≤ (IR (k + 1)).left := by
      dsimp only [flushMove] at h
      linarith [show γ * (IR k).length = (IR k).length - (1 - γ) * (IR k).length by ring]
    rw [hlenR k] at hstep
    linarith [show (1 - γ) * (q ^ k * I₀.length) = ((1 - γ) * I₀.length) * q ^ k by ring]
  have hLb := telescope_sub_le (x := fun k ↦ (IL k).right) (c := (1 - γ) * I₀.length) hq hLs m
  have hRb := telescope_sub_le (x := fun k ↦ -(IR k).left) (c := (1 - γ) * I₀.length) hq hRs m
  rw [hL0] at hLb; rw [hR0] at hRb
  rw [show (1 - γ) * I₀.length * ((1 - q ^ m) / (1 - q)) =
    I₀.length * ((1 - γ) * (1 - q ^ m) / (1 - q)) by ring] at hLb hRb
  have hd : I₀.length = I₀.right - I₀.left := Interval.length_def I₀
  have hid : I₀.length * (-1 + 2 * (1 - γ) * (1 - q ^ m) / (1 - q)) =
      -I₀.length + 2 * (I₀.length * ((1 - γ) * (1 - q ^ m) / (1 - q))) := by ring
  exact ⟨hLb, by linarith, by linarith⟩

private lemma exists_flushPush_steps {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hgap : 2 - 1 / b < a) :
    ∃ M : ℕ, 1 ≤ M ∧ 0 < -1 + 2 * (1 - b) * (1 - (a * b) ^ M) / (1 - a * b) ∧
      2 * (a * b) ^ M ≤ 1 - (-1 + 2 * (1 - b) * (1 - (a * b) ^ M) / (1 - a * b)) := by
  have hq0 : 0 < a * b := mul_pos ha0 hb0
  have hqb : a * b ≤ b := mul_le_of_le_one_left hb0.le ha1.le
  have hq1 : a * b < 1 := lt_of_le_of_lt hqb hb1
  have h1q : 0 < 1 - a * b := sub_pos.mpr hq1; have h1q_ne : 1 - a * b ≠ 0 := h1q.ne'
  have hpos : 0 < 1 - 2 * b + a * b := by
    have h1 : (2 - 1 / b) * b < a * b := mul_lt_mul_of_pos_right hgap hb0
    have h2 : (2 - 1 / b) * b = 2 * b - 1 := by field_simp
    linarith
  have htend0 : Filter.Tendsto (fun m : ℕ ↦ (a * b) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have htend : Filter.Tendsto (fun m : ℕ ↦ -1 + 2 * (1 - b) * (1 - (a * b) ^ m) / (1 - a * b))
      Filter.atTop (nhds (-1 + 2 * (1 - b) * (1 - 0) / (1 - a * b))) :=
    (((tendsto_const_nhds.sub htend0).const_mul (2 * (1 - b))).div_const (1 - a * b)).const_add (-1)
  have hlim_eq : -1 + 2 * (1 - b) * (1 - 0) / (1 - a * b) = (1 - 2 * b + a * b) / (1 - a * b) := by
    rw [eq_div_iff h1q_ne, add_mul, div_mul_cancel₀ _ h1q_ne]; ring
  rw [hlim_eq] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (lt_mem_nhds (div_pos hpos h1q)))
  refine ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1), ?_⟩
  have hpow : (a * b) ^ max N 1 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hdiff : 1 - (-1 + 2 * (1 - b) * (1 - (a * b) ^ max N 1) / (1 - a * b)) -
      2 * (a * b) ^ max N 1 = 2 * (1 - (a * b) ^ max N 1) * (b - a * b) / (1 - a * b) := by
    rw [eq_div_iff h1q_ne, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ h1q_ne]; ring
  have hnn : 0 ≤ 2 * (1 - (a * b) ^ max N 1) * (b - a * b) / (1 - a * b) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpow)) (sub_nonneg.mpr hqb))
      h1q.le
  linarith

private def bitPrefix (s : ℕ → Bool) (n : ℕ) : Fin n → Bool := fun i ↦ s i.val

private lemma bitPrefix_succ (s : ℕ → Bool) (n : ℕ) :
    bitPrefix s (n + 1) = Fin.snoc (bitPrefix s n) (s n) := funext fun i ↦
  Fin.lastCases (by simp [bitPrefix, Fin.snoc_last])
    (fun j ↦ by simp [bitPrefix, Fin.snoc_castSucc]) i

private lemma cantor_scheme_properties (node : (n : ℕ) → (Fin n → Bool) → Interval)
    {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr0 : 0 < r) (h2r : 2 * r < 1)
    (hlen : ∀ n w, (node n w).length = L₀ * r ^ n)
    (hsub : ∀ n w b, (node (n + 1) (Fin.snoc w b)).toSet ⊆ (node n w).toSet)
    (hgap : ∀ n w,
      (node (n + 1) (Fin.snoc w false)).right < (node (n + 1) (Fin.snoc w true)).left) :
    let P : Set ℝ := ⋂ n : ℕ, ⋃ w : Fin n → Bool, (node n w).toSet
    P ⊆ (node 0 Fin.elim0).toSet ∧ IsCompact P ∧ Perfect P ∧ P.Nonempty ∧
      MeasureTheory.volume P = 0 ∧ IsNowhereDense P ∧
      ∃ e : (ℕ → Bool) ≃ₜ P,
        ∀ (s : ℕ → Bool) (n : ℕ), (e s : ℝ) ∈ (node n (bitPrefix s n)).toSet := by
  intro P
  have hr1 : r < 1 := by linarith
  have hpos : ∀ n w, 0 < (node n w).length := fun n w ↦ by
    rw [hlen n w]; exact mul_pos hL₀ (pow_pos hr0 n)
  have hsub_init : ∀ (n : ℕ) (w : Fin (n + 1) → Bool),
      (node (n + 1) w).toSet ⊆ (node n (Fin.init w)).toSet := fun n w ↦ by
    simpa only [Fin.snoc_init_self] using hsub n (Fin.init w) (w (Fin.last n))
  have hdisj : ∀ (n : ℕ) {u v : Fin n → Bool}, u ≠ v →
      Disjoint (node n u).toSet (node n v).toSet := by
    intro n; induction n with
    | zero => intro _ _ huv; exact absurd (funext fun i ↦ Fin.elim0 i) huv
    | succ n ih =>
      intro u v huv
      by_cases hinit : Fin.init u = Fin.init v
      · have hlast : u (Fin.last n) ≠ v (Fin.last n) := fun hl ↦ huv <| by
          rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, hinit, hl]
        rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, ← hinit]
        cases hu : u (Fin.last n) <;> cases hv : v (Fin.last n)
        · exact absurd (hu.trans hv.symm) hlast
        · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            rw [Interval.mem_toSet_iff] at h1 h2; linarith [hgap n (Fin.init u)]
        · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            rw [Interval.mem_toSet_iff] at h1 h2; linarith [hgap n (Fin.init u)]
        · exact absurd (hu.trans hv.symm) hlast
      · exact (ih hinit).mono (hsub_init n u) (hsub_init n v)
  have hPsub0 : P ⊆ (node 0 Fin.elim0).toSet := fun _ hx ↦ by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0)
    rwa [show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i] at hw
  have hPclosed : IsClosed P :=
    isClosed_iInter fun n ↦ isClosed_iUnion_of_finite fun w ↦ (node n w).isClosed_toSet
  have htend_len : Filter.Tendsto (fun n : ℕ ↦ L₀ * r ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul L₀
  have hdist_le : ∀ {x y : ℝ} {n : ℕ} {w : Fin n → Bool},
      x ∈ (node n w).toSet → y ∈ (node n w).toSet → |y - x| ≤ L₀ * r ^ n :=
    fun {_ _ n w} hx hy ↦ by
      rw [Interval.mem_toSet_iff] at hx hy
      have hl : (node n w).right - (node n w).left = L₀ * r ^ n := by
        rw [← Interval.length_def, hlen]
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hbranch_uniq : ∀ s : ℕ → Bool, ∃! x : ℝ, x ∈ ⋂ n : ℕ, (node n (bitPrefix s n)).toSet := by
    intro s
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (node n (bitPrefix s n)).toSet)
      (fun n ↦ by rw [bitPrefix_succ]; exact hsub n (bitPrefix s n) (s n))
      (fun n ↦ (Interval.nonempty_toSet_iff _).mpr (hpos n _).le)
      (Interval.isCompact_toSet _) (fun n ↦ Interval.isClosed_toSet _)
    refine ⟨x, hx, fun y hy ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))⟩
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend_len fun n ↦
      hdist_le (Set.mem_iInter.mp hx n) (Set.mem_iInter.mp hy n)
  let Φ : (ℕ → Bool) → ℝ := fun s ↦ (hbranch_uniq s).choose
  have hΦ_node : ∀ s n, Φ s ∈ (node n (bitPrefix s n)).toSet := fun s n ↦
    Set.mem_iInter.mp (hbranch_uniq s).choose_spec.1 n
  have hΦ_P : ∀ s, Φ s ∈ P := fun s ↦
    Set.mem_iInter.mpr fun n ↦ Set.mem_iUnion.mpr ⟨bitPrefix s n, hΦ_node s n⟩
  have hΦ_inj : Function.Injective Φ := fun s t hst ↦ by
    by_contra hne
    have hex : ∃ k : ℕ, s k ≠ t k := by by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨k, hk⟩ := hex
    exact Set.disjoint_left.mp (hdisj (k + 1) fun h ↦ hk (congrFun h (Fin.last k)))
      (hΦ_node s (k + 1)) (hst ▸ hΦ_node t (k + 1))
  have hΦ_surj : ∀ x ∈ P, ∃ s : ℕ → Bool, Φ s = x := fun x hx ↦ by
    choose w hw using fun n : ℕ ↦ Set.mem_iUnion.mp (Set.mem_iInter.mp hx n)
    have hw_init : ∀ n : ℕ, Fin.init (w (n + 1)) = w n := fun n ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj n hne) (hsub_init n (w (n + 1)) (hw (n + 1))) (hw n)
    let s : ℕ → Bool := fun k ↦ w (k + 1) (Fin.last k)
    have hs_eq : ∀ n : ℕ, bitPrefix s n = w n := fun n ↦ by
      induction n with
      | zero => exact funext fun i ↦ Fin.elim0 i
      | succ n ih => rw [bitPrefix_succ, ih, ← hw_init n]; exact Fin.snoc_init_self (w (n + 1))
    exact ⟨s, ((hbranch_uniq s).choose_spec.2 x
      (Set.mem_iInter.mpr fun n ↦ by rw [hs_eq n]; exact hw n)).symm⟩
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦ by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_len.eventually (gt_mem_nhds hε))
    have hUopen : IsOpen (⋂ i : Fin N, (fun t : ℕ → Bool ↦ t i.val) ⁻¹' {s i.val}) :=
      isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {s i.val}).preimage (continuous_apply i.val)
    refine Filter.mem_of_superset (hUopen.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl)) fun t ht ↦ ?_
    have hpeq : bitPrefix t N = bitPrefix s N := funext fun i ↦
      Set.mem_singleton_iff.mp (Set.mem_iInter.mp ht i)
    change dist (Φ t) (Φ s) < ε; rw [Real.dist_eq]
    exact (hdist_le (hΦ_node s N) (hpeq ▸ hΦ_node t N)).trans_lt (hN N le_rfl)
  let e : (ℕ → Bool) ≃ₜ P := (hΦ_cont.subtype_mk hΦ_P).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun s ↦ ⟨Φ s, hΦ_P s⟩)
      ⟨fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ let ⟨s, hs⟩ := hΦ_surj x hx; ⟨s, Subtype.ext hs⟩⟩)
  have hPperfect : Perfect P := ⟨hPclosed, preperfect_iff_nhds.mpr fun x hx U hU ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU; obtain ⟨s, rfl⟩ := hΦ_surj x hx
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_len.eventually (gt_mem_nhds hε))
    let s' : ℕ → Bool := Function.update s N (!(s N))
    have hsne : s' ≠ s := fun heq ↦ by
      have h := congrFun heq N; simp only [s', Function.update_self] at h
      cases hsn : s N <;> simp [hsn] at h
    have hpeq : bitPrefix s' N = bitPrefix s N := funext fun i ↦ by
      simp only [bitPrefix, s', Function.update_of_ne (ne_of_lt i.isLt)]
    refine ⟨Φ s', ⟨hball ?_, hΦ_P s'⟩, fun h ↦ hsne (hΦ_inj h)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hdist_le (hΦ_node s N) (hpeq ▸ hΦ_node s' N)).trans_lt (hN N le_rfl)⟩
  have hPvol : MeasureTheory.volume P = 0 := by
    have hle : ∀ n : ℕ, MeasureTheory.volume P ≤ ENNReal.ofReal (L₀ * (2 * r) ^ n) := fun n ↦
      calc MeasureTheory.volume P
          ≤ MeasureTheory.volume (⋃ w : Fin n → Bool, (node n w).toSet) :=
            MeasureTheory.measure_mono (Set.iInter_subset _ n)
        _ ≤ ∑ w : Fin n → Bool, MeasureTheory.volume (node n w).toSet :=
            MeasureTheory.measure_iUnion_fintype_le _ _
        _ = ∑ _w : Fin n → Bool, ENNReal.ofReal (L₀ * r ^ n) := Finset.sum_congr rfl fun w _ ↦ by
            rw [Interval.toSet_def, Real.volume_Icc, ← Interval.length_def, hlen n w]
        _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞) * ENNReal.ofReal (L₀ * r ^ n) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (L₀ * (2 * r) ^ n) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [show ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) by simp,
              ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have htendE : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (L₀ * (2 * r) ^ n))
        Filter.atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) h2r).const_mul L₀)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htendE hle) bot_le
  have hPnd : IsNowhereDense P := by
    rw [IsNowhereDense, hPclosed.closure_eq]; by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hsubI : Set.Ioo (x - ε) (x + ε) ⊆ P := fun _ hy ↦ interior_subset <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hpos_vol : 0 < MeasureTheory.volume (Set.Ioo (x - ε) (x + ε)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_irrefl _ (hpos_vol.trans_le ((MeasureTheory.measure_mono hsubI).trans_eq hPvol))
  exact ⟨hPsub0, (node 0 Fin.elim0).isCompact_toSet.of_isClosed_subset hPclosed hPsub0,
    hPperfect, ⟨Φ (fun _ ↦ false), hΦ_P _⟩, hPvol, hPnd, ⟨e, fun s n ↦ hΦ_node s n⟩⟩

private lemma not_countable_of_homeomorph_cantor {P : Set ℝ} (e : (ℕ → Bool) ≃ₜ P) :
    ¬ P.Countable := by
  classical
  intro hcnt
  obtain ⟨g, hg⟩ := hcnt.exists_eq_range ⟨(e (fun _ ↦ false) : ℝ), (e (fun _ ↦ false)).2⟩
  let d : ℕ → Bool := fun n ↦
    if h : ∃ s : ℕ → Bool, (e s : ℝ) = g n then !(h.choose n) else false
  obtain ⟨n, hn⟩ := (hg ▸ (e d).2 : (e d : ℝ) ∈ Set.range g)
  have hex : ∃ s : ℕ → Bool, (e s : ℝ) = g n := ⟨d, hn.symm⟩
  have hch : hex.choose = d := e.injective (Subtype.ext (hex.choose_spec.trans hn))
  have hdn : d n = !(hex.choose n) := by simp only [d, hex, ↓reduceDIte]
  rw [hch] at hdn; cases h : d n <;> simp [h] at hdn

/-! ### Flush-push iteration and binary prefix trees -/

private def alicePush (β : ℝ) (τ : AliceStrategy) (side : Bool) :
    (m : ℕ) → {n : ℕ} → (Fin (n + 1) → Interval) → (Fin (n + m + 1) → Interval)
  | 0, _, B => B
  | m + 1, n, B =>
    snocI (alicePush β τ side m B) (flushMove side β (τ (n + m) (alicePush β τ side m B)))

private lemma alicePush_extends (β : ℝ) (τ : AliceStrategy) (side : Bool)
    {n : ℕ} (B : Fin (n + 1) → Interval) (m : ℕ) (i : Fin (n + 1)) :
    alicePush β τ side m B ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = B i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : i.val < n + m + 1 := Nat.lt_of_lt_of_le i.isLt (by omega)
    exact (snocI_of_lt _ _ ⟨i.val, Nat.lt_succ_of_lt hlt⟩ hlt).trans ih

private lemma prefixAlice_snoc_castSucc (τ : AliceStrategy) {n : ℕ}
    (B : Fin (n + 1) → Interval) (b : Interval) (k : Fin n) :
    prefixAlice τ (snocI B b) k.castSucc = prefixAlice τ B k := by
  rw [prefixAlice_apply, prefixAlice_apply]; congr 1; funext i
  exact snocI_of_lt B b ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩
    (by have := i.isLt; have := k.isLt; simp only [Fin.val_castSucc] at *; omega)

private lemma prefixAlice_snoc_last (τ : AliceStrategy) {n : ℕ}
    (B : Fin (n + 1) → Interval) (b : Interval) :
    prefixAlice τ (snocI B b) (Fin.last n) = τ n B := by
  rw [prefixAlice_apply]; congr 1; funext i; exact snocI_of_lt B b _ i.isLt

private lemma alicePush_legal {α β : ℝ} {B₀ : Interval} {τ : AliceStrategy}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hτ : IsLegalAliceStrategyFrom α β B₀ τ)
    (side : Bool) {n : ℕ} (B : Fin (n + 1) → Interval) (hB0 : B 0 = B₀)
    (hpre : IsLegalBobPrefix α β n B (prefixAlice τ B)) :
    ∀ m : ℕ, IsLegalBobPrefix α β (n + m) (alicePush β τ side m B)
      (prefixAlice τ (alicePush β τ side m B))
  | 0 => hpre
  | m + 1 => by
    have ih := alicePush_legal hβ0 hβ1 hτ side B hB0 hpre m
    set Bprev := alicePush β τ side m B
    have hAmove : IsLegalMove α (Bprev (Fin.last (n + m))) (τ (n + m) Bprev) :=
      (isLegalAliceStrategyFrom_iff ..).mp hτ (n + m) Bprev
        ((alicePush_extends β τ side B m 0).trans hB0) ih
    have hBmove := isLegalMove_flushMove side hβ0 hβ1 ((isLegalMove_iff ..).mp hAmove).1
    rw [isLegalBobPrefix_iff] at ih ⊢
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · change IsPosInterval (snocI Bprev _ 0)
      rw [snocI_of_lt _ _ _ (Nat.zero_lt_succ _)]; exact ih.1
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · change IsLegalMove α (snocI Bprev _ (Fin.last (n + m)).castSucc)
          (prefixAlice τ (snocI Bprev _) (Fin.last (n + m)))
        rw [snocI_castSucc, prefixAlice_snoc_last]; exact hAmove
      · change IsLegalMove α (snocI Bprev _ j.castSucc.castSucc)
          (prefixAlice τ (snocI Bprev _) j.castSucc)
        rw [snocI_castSucc, prefixAlice_snoc_castSucc]; exact ih.2.1 j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · change IsLegalMove β (prefixAlice τ (snocI Bprev _) (Fin.last (n + m)))
          (snocI Bprev _ (Fin.last (n + m + 1)))
        rw [prefixAlice_snoc_last, snocI_last]; exact hBmove
      · change IsLegalMove β (prefixAlice τ (snocI Bprev _) j.castSucc)
          (snocI Bprev _ j.succ.castSucc)
        rw [prefixAlice_snoc_castSucc, snocI_castSucc]; exact ih.2.2 j

private lemma alicePush_interval_props {α β : ℝ} {B₀ : Interval} {τ : AliceStrategy}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hτ : IsLegalAliceStrategyFrom α β B₀ τ)
    (side : Bool) {n : ℕ} (B : Fin (n + 1) → Interval) (hB0 : B 0 = B₀)
    (hpre : IsLegalBobPrefix α β n B (prefixAlice τ B)) :
    let A : ℕ → Interval := fun k ↦ τ (n + k) (alicePush β τ side k B)
    (∀ k, (A k).length = (α * β) ^ k * (τ n B).length) ∧
    (∀ k, (A (k + 1)).toSet ⊆ (flushMove side β (A k)).toSet) ∧
    (∀ k, (A k).toSet ⊆ (τ n B).toSet) ∧ (∀ k, IsPosInterval (A k)) := by
  intro A
  have hleg : ∀ k, IsLegalMove α ((alicePush β τ side k B) (Fin.last (n + k))) (A k) := fun k ↦
    (isLegalAliceStrategyFrom_iff ..).mp hτ (n + k) (alicePush β τ side k B)
      ((alicePush_extends β τ side B k 0).trans hB0)
      (alicePush_legal hβ0 hβ1 hτ side B hB0 hpre k)
  have hpos : ∀ k, IsPosInterval (A k) := fun k ↦ ((isLegalMove_iff ..).mp (hleg k)).1
  have hlast : ∀ k, alicePush β τ side (k + 1) B (Fin.last (n + (k + 1))) =
      flushMove side β (A k) := fun k ↦ snocI_last _ _
  have hsub_flush : ∀ k, (A (k + 1)).toSet ⊆ (flushMove side β (A k)).toSet := fun k ↦ by
    simpa only [hlast k] using ((isLegalMove_iff ..).mp (hleg (k + 1))).2.1
  have hsub0 : ∀ k, (A k).toSet ⊆ (τ n B).toSet := fun k ↦ by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih =>
      exact (hsub_flush k).trans
        (((isLegalMove_iff ..).mp (isLegalMove_flushMove side hβ0 hβ1 (hpos k))).2.1.trans ih)
  have hlen : ∀ k, (A k).length = (α * β) ^ k * (τ n B).length := fun k ↦ by
    induction k with
    | zero => simp [A, alicePush]
    | succ k ih =>
      have hl := ((isLegalMove_iff ..).mp (hleg (k + 1))).2.2
      rw [hlast k, length_flushMove, ih] at hl; rw [hl, pow_succ]; ring
  exact ⟨hlen, hsub_flush, hsub0, hpos⟩

private def bobPush (α : ℝ) (σ : BobStrategy) (side : Bool) :
    (m : ℕ) → {n : ℕ} → (Fin n → Interval) → (Fin (n + m) → Interval)
  | 0, _, A => A
  | m + 1, n, A =>
    snocI (bobPush α σ side m A) (flushMove side α (σ (n + m) (bobPush α σ side m A)))

private lemma bobPush_extends (α : ℝ) (σ : BobStrategy) (side : Bool)
    {n : ℕ} (A : Fin n → Interval) (m : ℕ) (i : Fin n) :
    bobPush α σ side m A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩ = A i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : i.val < n + m := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)
    exact (snocI_of_lt _ _ ⟨i.val, Nat.lt_succ_of_lt hlt⟩ hlt).trans ih

private lemma prefixBob_snoc_castSucc (σ : BobStrategy) {n : ℕ}
    (A : Fin n → Interval) (a : Interval) (k : Fin n) :
    prefixBob σ (snocI A a) k.castSucc = prefixBob σ A k := by
  rw [prefixBob_apply, prefixBob_apply]; congr 1; funext i
  exact snocI_of_lt A a ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩
    (by have := i.isLt; have := k.isLt; simp only [Fin.val_castSucc] at *; omega)

private lemma prefixBob_snoc_last (σ : BobStrategy) {n : ℕ}
    (A : Fin n → Interval) (a : Interval) :
    prefixBob σ (snocI A a) (Fin.last n) = σ n A := by
  rw [prefixBob_apply]; congr 1; funext i; exact snocI_of_lt A a _ i.isLt

private lemma bob_isPosInterval_of_legal {α β : ℝ} {σ : BobStrategy}
    (hσ : IsLegalBobStrategy α β σ) :
    ∀ {n : ℕ} (A : Fin n → Interval),
      IsLegalAlicePrefix α β n (prefixBob σ A) A → IsPosInterval (σ n A)
  | 0, A, _ => by
    rw [show A = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
    exact ((isLegalBobStrategy_iff ..).mp hσ).1
  | k + 1, A, hpre =>
    ((isLegalMove_iff ..).mp (((isLegalBobStrategy_iff ..).mp hσ).2 k A hpre)).1

private lemma bob_legalMove_last {α β : ℝ} {σ : BobStrategy} (hσ : IsLegalBobStrategy α β σ)
    {N : ℕ} (hN : 0 < N) (A : Fin N → Interval)
    (hpre : IsLegalAlicePrefix α β N (prefixBob σ A) A) :
    IsLegalMove β (A ⟨N - 1, by omega⟩) (σ N A) := by
  cases N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ k => exact ((isLegalBobStrategy_iff ..).mp hσ).2 k A hpre

private lemma bobPush_legal {α β : ℝ} {σ : BobStrategy}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : IsLegalBobStrategy α β σ)
    (side : Bool) {n : ℕ} (A : Fin n → Interval)
    (hpre : IsLegalAlicePrefix α β n (prefixBob σ A) A) :
    ∀ m : ℕ, IsLegalAlicePrefix α β (n + m) (prefixBob σ (bobPush α σ side m A))
      (bobPush α σ side m A)
  | 0 => hpre
  | m + 1 => by
    have ih := bobPush_legal hα0 hα1 hσ side A hpre m
    set Aprev := bobPush α σ side m A
    have hAmove := isLegalMove_flushMove side hα0 hα1 (bob_isPosInterval_of_legal hσ Aprev ih)
    set an := flushMove side α (σ (n + m) Aprev)
    rw [isLegalAlicePrefix_iff] at ih ⊢
    refine ⟨fun _ ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
    · change IsPosInterval (prefixBob σ (snocI Aprev an) 0)
      rw [prefixBob_apply]
      have he : (fun i : Fin 0 ↦ snocI Aprev an ⟨i.val, by omega⟩) = Fin.elim0 :=
        funext fun i ↦ Fin.elim0 i
      simpa only [Fin.val_zero, he] using ((isLegalBobStrategy_iff ..).mp hσ).1
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · change IsLegalMove α (prefixBob σ (snocI Aprev an) (Fin.last (n + m)))
          (snocI Aprev an (Fin.last (n + m)))
        rw [prefixBob_snoc_last, snocI_last]; exact hAmove
      · change IsLegalMove α (prefixBob σ (snocI Aprev an) j.castSucc) (snocI Aprev an j.castSucc)
        rw [prefixBob_snoc_castSucc, snocI_castSucc]; exact ih.2.1 j
    · have hklt : k.val < n + m := by omega
      change IsLegalMove β (snocI Aprev an k) (prefixBob σ (snocI Aprev an) ⟨k.val + 1, hk⟩)
      rw [snocI_of_lt Aprev an k hklt]
      by_cases hlt : k.val + 1 < n + m
      · rw [show prefixBob σ (snocI Aprev an) ⟨k.val + 1, hk⟩ =
            prefixBob σ Aprev ⟨k.val + 1, hlt⟩ from
          prefixBob_snoc_castSucc σ Aprev an ⟨k.val + 1, hlt⟩]
        exact ih.2.2 ⟨k.val, hklt⟩ hlt
      · have hkeq : k.val + 1 = n + m := by omega
        rw [show (⟨k.val + 1, hk⟩ : Fin (n + m + 1)) = Fin.last (n + m) from Fin.ext hkeq,
          prefixBob_snoc_last]
        have hlast := bob_legalMove_last hσ (by omega) Aprev ((isLegalAlicePrefix_iff ..).mpr ih)
        rwa [show (⟨n + m - 1, by omega⟩ : Fin (n + m)) = ⟨k.val, hklt⟩ from
          Fin.ext (show n + m - 1 = k.val by omega)] at hlast

private lemma bobPush_interval_props {α β : ℝ} {σ : BobStrategy}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : IsLegalBobStrategy α β σ)
    (side : Bool) {n : ℕ} (A : Fin n → Interval)
    (hpre : IsLegalAlicePrefix α β n (prefixBob σ A) A) :
    let B : ℕ → Interval := fun k ↦ σ (n + k) (bobPush α σ side k A)
    (∀ k, (B k).length = (α * β) ^ k * (σ n A).length) ∧
    (∀ k, (B (k + 1)).toSet ⊆ (flushMove side α (B k)).toSet) ∧
    (∀ k, (B k).toSet ⊆ (σ n A).toSet) ∧ (∀ k, IsPosInterval (B k)) := by
  intro B
  have hleg_pre : ∀ k, IsLegalAlicePrefix α β (n + k)
      (prefixBob σ (bobPush α σ side k A)) (bobPush α σ side k A) :=
    bobPush_legal hα0 hα1 hσ side A hpre
  have hpos : ∀ k, IsPosInterval (B k) := fun k ↦ bob_isPosInterval_of_legal hσ _ (hleg_pre k)
  have hstep_move : ∀ k, IsLegalMove β (flushMove side α (B k)) (B (k + 1)) := fun k ↦ by
    have hm := ((isLegalBobStrategy_iff ..).mp hσ).2 (n + k) (bobPush α σ side (k + 1) A)
      (hleg_pre (k + 1))
    rw [show bobPush α σ side (k + 1) A (Fin.last (n + k)) = flushMove side α (B k) from
      snocI_last _ _] at hm; exact hm
  have hsub_flush : ∀ k, (B (k + 1)).toSet ⊆ (flushMove side α (B k)).toSet := fun k ↦
    ((isLegalMove_iff ..).mp (hstep_move k)).2.1
  have hsub0 : ∀ k, (B k).toSet ⊆ (σ n A).toSet := fun k ↦ by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih =>
      exact (hsub_flush k).trans
        (((isLegalMove_iff ..).mp (isLegalMove_flushMove side hα0 hα1 (hpos k))).2.1.trans ih)
  have hlen : ∀ k, (B k).length = (α * β) ^ k * (σ n A).length := fun k ↦ by
    induction k with
    | zero => simp [B, bobPush]
    | succ k ih =>
      have hl := ((isLegalMove_iff ..).mp (hstep_move k)).2.2
      rw [length_flushMove, ih] at hl; rw [hl, pow_succ]; ring
  exact ⟨hlen, hsub_flush, hsub0, hpos⟩

private def aliceTree (β : ℝ) (τ : AliceStrategy) (M : ℕ) (B₀ : Interval) :
    (k : ℕ) → (Fin k → Bool) → (Fin (M * k + 1) → Interval)
  | 0, _ => fun _ ↦ B₀
  | k + 1, w => alicePush β τ (w (Fin.last k)) M (aliceTree β τ M B₀ k (Fin.init w))

private lemma aliceTree_snoc (β : ℝ) (τ : AliceStrategy) (M : ℕ) (B₀ : Interval)
    (k : ℕ) (w : Fin k → Bool) (b : Bool) :
    aliceTree β τ M B₀ (k + 1) (Fin.snoc w b) = alicePush β τ b M (aliceTree β τ M B₀ k w) := by
  simp only [aliceTree, Fin.snoc_last, Fin.init_snoc]

private lemma aliceTree_prefix_eq (β : ℝ) (τ : AliceStrategy) (M : ℕ) (B₀ : Interval)
    (s : ℕ → Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (j : Fin (M * k₁ + 1)) :
    aliceTree β τ M B₀ k₂ (bitPrefix s k₂)
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.mul_le_mul_left M hk) 1)⟩ =
      aliceTree β τ M B₀ k₁ (bitPrefix s k₁) j := by
  induction k₂, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hj : j.val < M * k + 1 :=
      Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.mul_le_mul_left M hk) 1)
    rw [bitPrefix_succ, aliceTree_snoc]
    exact (alicePush_extends β τ (s k) (aliceTree β τ M B₀ k (bitPrefix s k)) M ⟨j.val, hj⟩).trans
      ih

private def bobTree (α : ℝ) (σ : BobStrategy) (M : ℕ) :
    (k : ℕ) → (Fin k → Bool) → (Fin (M * k) → Interval)
  | 0, _ => Fin.elim0
  | k + 1, w => bobPush α σ (w (Fin.last k)) M (bobTree α σ M k (Fin.init w))

private lemma bobTree_snoc (α : ℝ) (σ : BobStrategy) (M : ℕ)
    (k : ℕ) (w : Fin k → Bool) (b : Bool) :
    bobTree α σ M (k + 1) (Fin.snoc w b) = bobPush α σ b M (bobTree α σ M k w) := by
  simp only [bobTree, Fin.snoc_last, Fin.init_snoc]

private lemma bobTree_prefix_eq (α : ℝ) (σ : BobStrategy) (M : ℕ)
    (s : ℕ → Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (j : Fin (M * k₁)) :
    bobTree α σ M k₂ (bitPrefix s k₂)
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_left M hk)⟩ =
      bobTree α σ M k₁ (bitPrefix s k₁) j := by
  induction k₂, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hj : j.val < M * k := Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_left M hk)
    rw [bitPrefix_succ, bobTree_snoc]
    exact (bobPush_extends α σ (s k) (bobTree α σ M k (bitPrefix s k)) M ⟨j.val, hj⟩).trans ih

end PrivateHelpers

/-! ### Flush-push gap amplification -/

section FlushPush

/-- `m`-step flush-push endpoint and gap bounds against a legal Alice strategy `τ` starting from
`B₀`: pushing `m` rounds flush-left (`B_L`) and flush-right (`B_R`) from any legal prefix `B`
yields legal `(n + m)`-step extensions whose final Alice intervals have length
`(α * β) ^ m * (τ n B).length` and satisfy the geometric-series endpoint and separation bounds. -/
theorem exists_flushPush_bounds_of_isLegalAliceStrategyFrom
    {α β : ℝ} {B₀ : Interval} {τ : AliceStrategy}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : IsLegalAliceStrategyFrom α β B₀ τ)
    {n : ℕ} (B : Fin (n + 1) → Interval) (hB0 : B 0 = B₀)
    (hpre : IsLegalBobPrefix α β n B (prefixAlice τ B)) (m : ℕ) :
    ∃ B_L B_R : Fin (n + m + 1) → Interval,
      (∀ i : Fin (n + 1), B_L ⟨i.val, by omega⟩ = B i ∧ B_R ⟨i.val, by omega⟩ = B i) ∧
      IsLegalBobPrefix α β (n + m) B_L (prefixAlice τ B_L) ∧
      IsLegalBobPrefix α β (n + m) B_R (prefixAlice τ B_R) ∧
      (τ (n + m) B_L).toSet ⊆ (τ n B).toSet ∧ (τ (n + m) B_R).toSet ⊆ (τ n B).toSet ∧
      (τ (n + m) B_L).length = (α * β) ^ m * (τ n B).length ∧
      (τ (n + m) B_R).length = (α * β) ^ m * (τ n B).length ∧
      (τ (n + m) B_L).right ≤ (τ n B).right -
        (τ n B).length * ((1 - β) * (1 - (α * β) ^ m) / (1 - α * β)) ∧
      (τ n B).left + (τ n B).length * ((1 - β) * (1 - (α * β) ^ m) / (1 - α * β)) ≤
        (τ (n + m) B_R).left ∧
      (τ n B).length * (-1 + 2 * (1 - β) * (1 - (α * β) ^ m) / (1 - α * β)) ≤
        (τ (n + m) B_R).left - (τ (n + m) B_L).right := by
  have hαβ_lt : α * β < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
  have hL := alicePush_interval_props hβ0 hβ1.le hτ false B hB0 hpre
  have hR := alicePush_interval_props hβ0 hβ1.le hτ true B hB0 hpre
  have hgap := flushPush_gap_pair hαβ_lt.ne
    (fun k ↦ τ (n + k) (alicePush β τ false k B)) (fun k ↦ τ (n + k) (alicePush β τ true k B))
    rfl rfl hL.1 hR.1 (fun k ↦ (hL.2.2.2 k).length_nonneg) (fun k ↦ (hR.2.2.2 k).length_nonneg)
    hL.2.1 hR.2.1 m
  exact ⟨alicePush β τ false m B, alicePush β τ true m B,
    fun i ↦ ⟨alicePush_extends β τ false B m i, alicePush_extends β τ true B m i⟩,
    alicePush_legal hβ0 hβ1.le hτ false B hB0 hpre m,
    alicePush_legal hβ0 hβ1.le hτ true B hB0 hpre m,
    hL.2.2.1 m, hR.2.2.1 m, hL.1 m, hR.1 m, hgap.1, hgap.2.1, hgap.2.2⟩

/-- Separated `M`-step flush-push splitting against any legal Alice strategy when
`2 - 1 / β < α`: there exist `M ≥ 1` and `g > 0` depending only on `(α, β)` with
`2 * (α * β) ^ M ≤ 1 - g` such that every legal prefix ending at `A_n = τ n B` admits two legal
`M`-step extensions whose final Alice moves are separated by at least `g * (τ n B).length`. -/
theorem exists_flushPush_split_of_isLegalAliceStrategyFrom
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / β < α) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ g : ℝ, 0 < g ∧ 2 * (α * β) ^ M ≤ 1 - g ∧
      ∀ {B₀ : Interval} {τ : AliceStrategy}, IsLegalAliceStrategyFrom α β B₀ τ →
        ∀ {n : ℕ} (B : Fin (n + 1) → Interval), B 0 = B₀ →
          IsLegalBobPrefix α β n B (prefixAlice τ B) →
          ∃ B_L B_R : Fin (n + M + 1) → Interval,
            (∀ i : Fin (n + 1), B_L ⟨i.val, by omega⟩ = B i ∧ B_R ⟨i.val, by omega⟩ = B i) ∧
            IsLegalBobPrefix α β (n + M) B_L (prefixAlice τ B_L) ∧
            IsLegalBobPrefix α β (n + M) B_R (prefixAlice τ B_R) ∧
            (τ (n + M) B_L).toSet ⊆ (τ n B).toSet ∧ (τ (n + M) B_R).toSet ⊆ (τ n B).toSet ∧
            (τ (n + M) B_L).length = (α * β) ^ M * (τ n B).length ∧
            (τ (n + M) B_R).length = (α * β) ^ M * (τ n B).length ∧
            g * (τ n B).length ≤ (τ (n + M) B_R).left - (τ (n + M) B_L).right := by
  obtain ⟨M, hM, hgpos, h2r⟩ := exists_flushPush_steps hα0 hα1 hβ0 hβ1 hgap
  refine ⟨M, hM, -1 + 2 * (1 - β) * (1 - (α * β) ^ M) / (1 - α * β), hgpos, h2r,
    fun {_ _} hτ {_} B hB0 hpre ↦ ?_⟩
  obtain ⟨BL, BR, hext, hLleg, hRleg, hLsub, hRsub, hLlen, hRlen, _, _, hsep⟩ :=
    exists_flushPush_bounds_of_isLegalAliceStrategyFrom hα1 hβ0 hβ1 hτ B hB0 hpre M
  exact ⟨BL, BR, hext, hLleg, hRleg, hLsub, hRsub, hLlen, hRlen, by linarith⟩

/-- `m`-step flush-push endpoint and gap bounds against a legal Bob strategy `σ`: pushing `m` rounds
flush-left (`A_L`) and flush-right (`A_R`) from any legal prefix `A` yields legal `(n + m)`-step
extensions whose resulting Bob moves have length `(α * β) ^ m * (σ n A).length` and satisfy the
geometric-series endpoint and separation bounds. -/
theorem exists_flushPush_bounds_of_isLegalBobStrategy
    {α β : ℝ} {σ : BobStrategy}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : β < 1) (hσ : IsLegalBobStrategy α β σ)
    {n : ℕ} (A : Fin n → Interval)
    (hpre : IsLegalAlicePrefix α β n (prefixBob σ A) A) (m : ℕ) :
    ∃ A_L A_R : Fin (n + m) → Interval,
      (∀ i : Fin n, A_L ⟨i.val, by omega⟩ = A i ∧ A_R ⟨i.val, by omega⟩ = A i) ∧
      IsLegalAlicePrefix α β (n + m) (prefixBob σ A_L) A_L ∧
      IsLegalAlicePrefix α β (n + m) (prefixBob σ A_R) A_R ∧
      (σ (n + m) A_L).toSet ⊆ (σ n A).toSet ∧ (σ (n + m) A_R).toSet ⊆ (σ n A).toSet ∧
      (σ (n + m) A_L).length = (α * β) ^ m * (σ n A).length ∧
      (σ (n + m) A_R).length = (α * β) ^ m * (σ n A).length ∧
      (σ (n + m) A_L).right ≤ (σ n A).right -
        (σ n A).length * ((1 - α) * (1 - (α * β) ^ m) / (1 - α * β)) ∧
      (σ n A).left + (σ n A).length * ((1 - α) * (1 - (α * β) ^ m) / (1 - α * β)) ≤
        (σ (n + m) A_R).left ∧
      (σ n A).length * (-1 + 2 * (1 - α) * (1 - (α * β) ^ m) / (1 - α * β)) ≤
        (σ (n + m) A_R).left - (σ (n + m) A_L).right := by
  have hαβ_lt : α * β < 1 := (mul_lt_of_lt_one_right hα0 hβ1).trans hα1
  have hL := bobPush_interval_props hα0 hα1.le hσ false A hpre
  have hR := bobPush_interval_props hα0 hα1.le hσ true A hpre
  have hgap := flushPush_gap_pair hαβ_lt.ne
    (fun k ↦ σ (n + k) (bobPush α σ false k A)) (fun k ↦ σ (n + k) (bobPush α σ true k A))
    rfl rfl hL.1 hR.1 (fun k ↦ (hL.2.2.2 k).length_nonneg) (fun k ↦ (hR.2.2.2 k).length_nonneg)
    hL.2.1 hR.2.1 m
  exact ⟨bobPush α σ false m A, bobPush α σ true m A,
    fun i ↦ ⟨bobPush_extends α σ false A m i, bobPush_extends α σ true A m i⟩,
    bobPush_legal hα0 hα1.le hσ false A hpre m,
    bobPush_legal hα0 hα1.le hσ true A hpre m,
    hL.2.2.1 m, hR.2.2.1 m, hL.1 m, hR.1 m, hgap.1, hgap.2.1, hgap.2.2⟩

/-- Separated `M`-step flush-push splitting against any legal Bob strategy when
`2 - 1 / α < β`: there exist `M ≥ 1` and `g > 0` depending only on `(α, β)` with
`2 * (α * β) ^ M ≤ 1 - g` such that every legal prefix ending at `B_n = σ n A` admits two legal
`M`-step extensions whose resulting Bob moves are separated by at least `g * (σ n A).length`. -/
theorem exists_flushPush_split_of_isLegalBobStrategy
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / α < β) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ g : ℝ, 0 < g ∧ 2 * (α * β) ^ M ≤ 1 - g ∧
      ∀ {σ : BobStrategy}, IsLegalBobStrategy α β σ →
        ∀ {n : ℕ} (A : Fin n → Interval),
          IsLegalAlicePrefix α β n (prefixBob σ A) A →
          ∃ A_L A_R : Fin (n + M) → Interval,
            (∀ i : Fin n, A_L ⟨i.val, by omega⟩ = A i ∧ A_R ⟨i.val, by omega⟩ = A i) ∧
            IsLegalAlicePrefix α β (n + M) (prefixBob σ A_L) A_L ∧
            IsLegalAlicePrefix α β (n + M) (prefixBob σ A_R) A_R ∧
            (σ (n + M) A_L).toSet ⊆ (σ n A).toSet ∧ (σ (n + M) A_R).toSet ⊆ (σ n A).toSet ∧
            (σ (n + M) A_L).length = (α * β) ^ M * (σ n A).length ∧
            (σ (n + M) A_R).length = (α * β) ^ M * (σ n A).length ∧
            g * (σ n A).length ≤ (σ (n + M) A_R).left - (σ (n + M) A_L).right := by
  obtain ⟨M, hM, hgpos, h2r⟩ := exists_flushPush_steps hβ0 hβ1 hα0 hα1 hgap
  rw [mul_comm β α] at hgpos h2r
  refine ⟨M, hM, -1 + 2 * (1 - α) * (1 - (α * β) ^ M) / (1 - α * β), hgpos, h2r,
    fun {_} hσ {_} A hpre ↦ ?_⟩
  obtain ⟨AL, AR, hext, hLleg, hRleg, hLsub, hRsub, hLlen, hRlen, _, _, hsep⟩ :=
    exists_flushPush_bounds_of_isLegalBobStrategy hα0 hα1 hβ1 hσ A hpre M
  exact ⟨AL, AR, hext, hLleg, hRleg, hLsub, hRsub, hLlen, hRlen, by linarith⟩

end FlushPush

/-! ### Perfect null nowhere-dense subsets inside winning and outside losing sets -/

section PerfectSubsets

/-- Whenever `0 < α, β < 1` and `2 - 1 / β < α`, every `(α, β, B₀)`-winning set `T` (for positive
`B₀`) contains a nonempty compact perfect Lebesgue-null nowhere-dense subset `P ⊆ B₀.toSet`
homeomorphic to Cantor space `ℕ → Bool`. -/
theorem exists_cantor_null_nowhereDense_subset_of_isWinningFrom
    {α β : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / β < α) (hB₀ : IsPosInterval B₀) (hwin : IsWinningFrom α β B₀ T) :
    ∃ P : Set ℝ, P ⊆ T ∧ P ⊆ B₀.toSet ∧ IsCompact P ∧ Perfect P ∧ P.Nonempty ∧
      Nonempty ((ℕ → Bool) ≃ₜ P) ∧ MeasureTheory.volume P = 0 ∧ IsNowhereDense P := by
  obtain ⟨τ, hτ⟩ := (isWinningFrom_iff ..).mp hwin
  obtain ⟨hτleg, hτwin⟩ := (isWinningAliceStrategyFrom_iff ..).mp hτ
  obtain ⟨M, hM, hgpos, h2r⟩ := exists_flushPush_steps hα0 hα1 hβ0 hβ1 hgap
  set g : ℝ := -1 + 2 * (1 - β) * (1 - (α * β) ^ M) / (1 - α * β); set r : ℝ := (α * β) ^ M
  have hr0 : 0 < r := pow_pos (mul_pos hα0 hβ0) M; have h2r_lt : 2 * r < 1 := by linarith
  have hαβ_lt : α * β < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
  let tree := aliceTree β τ M B₀
  have htree0 : ∀ k w, tree k w 0 = B₀ := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro w; exact (alicePush_extends β τ _ _ M 0).trans (ih (Fin.init w))
  have htree_legal : ∀ k w, IsLegalBobPrefix α β (M * k) (tree k w) (prefixAlice τ (tree k w)) := by
    intro k; induction k with
    | zero =>
      intro _; rw [isLegalBobPrefix_iff]
      exact ⟨hB₀, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro w
      exact alicePush_legal hβ0 hβ1.le hτleg (w (Fin.last k))
        (tree k (Fin.init w)) (htree0 k (Fin.init w)) (ih (Fin.init w)) M
  let node : (k : ℕ) → (Fin k → Bool) → Interval := fun k w ↦ τ (M * k) (tree k w)
  have hA0_move : IsLegalMove α B₀ (node 0 Fin.elim0) :=
    (isLegalAliceStrategyFrom_iff ..).mp hτleg 0 (tree 0 Fin.elim0) rfl (htree_legal 0 Fin.elim0)
  have hA0_pos : 0 < (node 0 Fin.elim0).length := (((isLegalMove_iff ..).mp hA0_move).1).length_pos
  have hnode_len : ∀ k w, (node k w).length = (node 0 Fin.elim0).length * r ^ k := by
    intro k; induction k with
    | zero => intro w; rw [show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]; simp
    | succ k ih =>
      intro w; have hp := alicePush_interval_props hβ0 hβ1.le hτleg (w (Fin.last k))
        (tree k (Fin.init w)) (htree0 k (Fin.init w)) (htree_legal k (Fin.init w))
      have hs : (node (k + 1) w).length = r * (node k (Fin.init w)).length := hp.1 M
      rw [hs, ih (Fin.init w), pow_succ]; ring
  have hnode_sub : ∀ k w b, (node (k + 1) (Fin.snoc w b)).toSet ⊆ (node k w).toSet := fun k w b ↦ by
    have hp := alicePush_interval_props hβ0 hβ1.le hτleg b (tree k w) (htree0 k w) (htree_legal k w)
    change (τ (M * k + M) (aliceTree β τ M B₀ (k + 1) (Fin.snoc w b))).toSet ⊆ _
    rw [aliceTree_snoc]; exact hp.2.2.1 M
  have hnode_gap : ∀ k w,
      (node (k + 1) (Fin.snoc w false)).right < (node (k + 1) (Fin.snoc w true)).left := by
    intro k w
    have hL := alicePush_interval_props hβ0 hβ1.le hτleg false
      (tree k w) (htree0 k w) (htree_legal k w)
    have hR := alicePush_interval_props hβ0 hβ1.le hτleg true
      (tree k w) (htree0 k w) (htree_legal k w)
    have hsep := (flushPush_gap_pair hαβ_lt.ne
      (fun j ↦ τ (M * k + j) (alicePush β τ false j (tree k w)))
      (fun j ↦ τ (M * k + j) (alicePush β τ true j (tree k w))) rfl rfl hL.1 hR.1
      (fun j ↦ (hL.2.2.2 j).length_nonneg) (fun j ↦ (hR.2.2.2 j).length_nonneg)
      hL.2.1 hR.2.1 M).2.2
    have hpos_k : 0 < (node k w).length := by rw [hnode_len]; exact mul_pos hA0_pos (pow_pos hr0 k)
    have hAL : τ (M * k + M) (alicePush β τ false M (tree k w)) =
        node (k + 1) (Fin.snoc w false) := by
      change _ = τ (M * k + M) (aliceTree β τ M B₀ (k + 1) (Fin.snoc w false)); rw [aliceTree_snoc]
    have hAR : τ (M * k + M) (alicePush β τ true M (tree k w)) =
        node (k + 1) (Fin.snoc w true) := by
      change _ = τ (M * k + M) (aliceTree β τ M B₀ (k + 1) (Fin.snoc w true)); rw [aliceTree_snoc]
    rw [hAL, hAR] at hsep
    change (node k w).length * g ≤
      (node (k + 1) (Fin.snoc w true)).left - (node (k + 1) (Fin.snoc w false)).right at hsep
    linarith [mul_pos hpos_k hgpos]
  set P : Set ℝ := ⋂ n : ℕ, ⋃ w : Fin n → Bool, (node n w).toSet
  obtain ⟨hPsub0, hPcompact, hPperf, hPne, hPvol, hPnd, ⟨e, he⟩⟩ :=
    cantor_scheme_properties node hA0_pos hr0 h2r_lt hnode_len hnode_sub hnode_gap
  refine ⟨P, ?_, hPsub0.trans ((isLegalMove_iff ..).mp hA0_move).2.1,
    hPcompact, hPperf, hPne, ⟨e⟩, hPvol, hPnd⟩
  intro x hx; let s : ℕ → Bool := e.symm ⟨x, hx⟩
  have hxs : (e s : ℝ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  let B : ℕ → Interval := fun i ↦ tree (i + 1) (bitPrefix s (i + 1)) ⟨i, by nlinarith⟩
  have hB_agree : ∀ (k : ℕ) (j : Fin (M * k + 1)), B j.val = tree k (bitPrefix s k) j := fun k j ↦
    (le_total k (j.val + 1)).elim (fun h ↦ aliceTree_prefix_eq β τ M B₀ s h j)
      (fun h ↦ (aliceTree_prefix_eq β τ M B₀ s h ⟨j.val, by nlinarith⟩).symm)
  have hB0_eq : B 0 = B₀ := by
    simpa only [Fin.val_zero] using (hB_agree 0 0).trans (htree0 0 (bitPrefix s 0))
  have hA_eq : ∀ (i : ℕ) (hk : i < M * (i + 1)),
      prefixAlice τ (tree (i + 1) (bitPrefix s (i + 1))) ⟨i, hk⟩ = playAlice τ B i := fun i _ ↦ by
    rw [prefixAlice_apply, playAlice_apply]; congr 1; funext j
    exact (hB_agree (i + 1) ⟨j.val, by omega⟩).symm
  have hplay : IsLegalPlay α β B (playAlice τ B) := by
    rw [isLegalPlay_iff]; refine ⟨hB0_eq ▸ hB₀, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hk : i < M * (i + 1) := by nlinarith
      have hm := ((isLegalBobPrefix_iff ..).mp (htree_legal (i + 1) (bitPrefix s (i + 1)))).2.1
        ⟨i, hk⟩
      rwa [hA_eq i hk, ← hB_agree (i + 1) (⟨i, hk⟩ : Fin (M * (i + 1))).castSucc] at hm
    · have hk : i < M * (i + 1) := by nlinarith
      have hm := ((isLegalBobPrefix_iff ..).mp (htree_legal (i + 1) (bitPrefix s (i + 1)))).2.2
        ⟨i, hk⟩
      rwa [hA_eq i hk, ← hB_agree (i + 1) (⟨i, hk⟩ : Fin (M * (i + 1))).succ] at hm
  have hnode_eq : ∀ k : ℕ, playAlice τ B (M * k) = node k (bitPrefix s k) := fun k ↦ by
    rw [playAlice_apply]; congr 1; funext j; exact hB_agree k j
  refine hτwin B hB0_eq hplay (Set.mem_iInter.mpr fun i ↦ ?_)
  have hx_node : x ∈ (node i (bitPrefix s i)).toSet := hxs ▸ he s i
  rw [← hnode_eq i] at hx_node
  exact hplay.antitone_alice (Nat.le_mul_of_pos_left i hM) hx_node

/-- Whenever `0 < α, β < 1` and `2 - 1 / β < α`, every `(α, β, B₀)`-winning set `T` (for positive
`B₀`) contains a nonempty perfect Lebesgue-null nowhere-dense subset `P ⊆ B₀.toSet`. -/
theorem exists_perfect_measure_zero_isNowhereDense_subset_of_isWinningFrom
    {α β : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / β < α) (hB₀ : IsPosInterval B₀) (hwin : IsWinningFrom α β B₀ T) :
    ∃ P : Set ℝ, P ⊆ T ∧ P ⊆ B₀.toSet ∧ Perfect P ∧ P.Nonempty ∧
      MeasureTheory.volume P = 0 ∧ IsNowhereDense P := by
  obtain ⟨P, hPT, hPB₀, _, hPerf, hne, _, hvol, hnd⟩ :=
    exists_cantor_null_nowhereDense_subset_of_isWinningFrom hα0 hα1 hβ0 hβ1 hgap hB₀ hwin
  exact ⟨P, hPT, hPB₀, hPerf, hne, hvol, hnd⟩

/-- Whenever `0 < α, β < 1` and `2 - 1 / β < α`, every `(α, β)`-winning set `T` contains a
nonempty perfect Lebesgue-null nowhere-dense subset `P`. -/
theorem exists_perfect_measure_zero_isNowhereDense_subset_of_isWinning
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / β < α) (hwin : IsWinning α β T) :
    ∃ P : Set ℝ, P ⊆ T ∧ Perfect P ∧ P.Nonempty ∧
      MeasureTheory.volume P = 0 ∧ IsNowhereDense P := by
  have hB₀ : IsPosInterval ⟨0, 1⟩ := by rw [isPosInterval_iff, Interval.length_def]; norm_num
  obtain ⟨P, hPT, _, hPerf, hne, hvol, hnd⟩ :=
    exists_perfect_measure_zero_isNowhereDense_subset_of_isWinningFrom hα0 hα1 hβ0 hβ1 hgap hB₀
      ((isWinning_iff_forall_isWinningFrom.mp hwin) ⟨0, 1⟩ hB₀)
  exact ⟨P, hPT, hPerf, hne, hvol, hnd⟩

/-- Whenever `0 < α, β < 1` and `2 - 1 / α < β`, any winning Bob strategy `σ` against `T` yields a
nonempty compact perfect Lebesgue-null nowhere-dense subset `P ⊆ Tᶜ ∩ (σ 0 Fin.elim0).toSet`
homeomorphic to Cantor space `ℕ → Bool`. -/
theorem exists_cantor_null_nowhereDense_subset_compl_of_isWinningBobStrategy
    {α β : ℝ} {T : Set ℝ} {σ : BobStrategy}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / α < β) (hσwin : IsWinningBobStrategy α β T σ) :
    ∃ P : Set ℝ, P ⊆ Tᶜ ∧ P ⊆ (σ 0 Fin.elim0).toSet ∧ IsCompact P ∧ Perfect P ∧ P.Nonempty ∧
      Nonempty ((ℕ → Bool) ≃ₜ P) ∧ MeasureTheory.volume P = 0 ∧ IsNowhereDense P := by
  obtain ⟨hσleg, hσdisj⟩ := (isWinningBobStrategy_iff ..).mp hσwin
  obtain ⟨M, hM, hgpos, h2r⟩ := exists_flushPush_steps hβ0 hβ1 hα0 hα1 hgap
  rw [mul_comm β α] at hgpos h2r
  set g : ℝ := -1 + 2 * (1 - α) * (1 - (α * β) ^ M) / (1 - α * β); set r : ℝ := (α * β) ^ M
  have hr0 : 0 < r := pow_pos (mul_pos hα0 hβ0) M; have h2r_lt : 2 * r < 1 := by linarith
  have hαβ_lt : α * β < 1 := (mul_lt_of_lt_one_right hα0 hβ1).trans hα1
  let tree := bobTree α σ M
  have htree_legal : ∀ k w,
      IsLegalAlicePrefix α β (M * k) (prefixBob σ (tree k w)) (tree k w) := by
    intro k; induction k with
    | zero =>
      intro _; rw [isLegalAlicePrefix_iff]
      exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro w
      exact bobPush_legal hα0 hα1.le hσleg (w (Fin.last k))
        (tree k (Fin.init w)) (ih (Fin.init w)) M
  let node : (k : ℕ) → (Fin k → Bool) → Interval := fun k w ↦ σ (M * k) (tree k w)
  have hB0_pos : 0 < (node 0 Fin.elim0).length :=
    (((isLegalBobStrategy_iff ..).mp hσleg).1).length_pos
  have hnode_len : ∀ k w, (node k w).length = (node 0 Fin.elim0).length * r ^ k := by
    intro k; induction k with
    | zero => intro w; rw [show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]; simp
    | succ k ih =>
      intro w; have hp := bobPush_interval_props hα0 hα1.le hσleg (w (Fin.last k))
        (tree k (Fin.init w)) (htree_legal k (Fin.init w))
      have hs : (node (k + 1) w).length = r * (node k (Fin.init w)).length := hp.1 M
      rw [hs, ih (Fin.init w), pow_succ]; ring
  have hnode_sub : ∀ k w b, (node (k + 1) (Fin.snoc w b)).toSet ⊆ (node k w).toSet := fun k w b ↦ by
    have hp := bobPush_interval_props hα0 hα1.le hσleg b (tree k w) (htree_legal k w)
    change (σ (M * k + M) (bobTree α σ M (k + 1) (Fin.snoc w b))).toSet ⊆ _
    rw [bobTree_snoc]; exact hp.2.2.1 M
  have hnode_gap : ∀ k w,
      (node (k + 1) (Fin.snoc w false)).right < (node (k + 1) (Fin.snoc w true)).left := by
    intro k w
    have hL := bobPush_interval_props hα0 hα1.le hσleg false (tree k w) (htree_legal k w)
    have hR := bobPush_interval_props hα0 hα1.le hσleg true (tree k w) (htree_legal k w)
    have hsep := (flushPush_gap_pair hαβ_lt.ne
      (fun j ↦ σ (M * k + j) (bobPush α σ false j (tree k w)))
      (fun j ↦ σ (M * k + j) (bobPush α σ true j (tree k w))) rfl rfl hL.1 hR.1
      (fun j ↦ (hL.2.2.2 j).length_nonneg) (fun j ↦ (hR.2.2.2 j).length_nonneg)
      hL.2.1 hR.2.1 M).2.2
    have hpos_k : 0 < (node k w).length := by rw [hnode_len]; exact mul_pos hB0_pos (pow_pos hr0 k)
    have hBL : σ (M * k + M) (bobPush α σ false M (tree k w)) =
        node (k + 1) (Fin.snoc w false) := by
      change _ = σ (M * k + M) (bobTree α σ M (k + 1) (Fin.snoc w false)); rw [bobTree_snoc]
    have hBR : σ (M * k + M) (bobPush α σ true M (tree k w)) =
        node (k + 1) (Fin.snoc w true) := by
      change _ = σ (M * k + M) (bobTree α σ M (k + 1) (Fin.snoc w true)); rw [bobTree_snoc]
    rw [hBL, hBR] at hsep
    change (node k w).length * g ≤
      (node (k + 1) (Fin.snoc w true)).left - (node (k + 1) (Fin.snoc w false)).right at hsep
    linarith [mul_pos hpos_k hgpos]
  set P : Set ℝ := ⋂ n : ℕ, ⋃ w : Fin n → Bool, (node n w).toSet
  obtain ⟨hPsub0, hPcompact, hPperf, hPne, hPvol, hPnd, ⟨e, he⟩⟩ :=
    cantor_scheme_properties node hB0_pos hr0 h2r_lt hnode_len hnode_sub hnode_gap
  refine ⟨P, ?_, hPsub0, hPcompact, hPperf, hPne, ⟨e⟩, hPvol, hPnd⟩
  intro x hx; let s : ℕ → Bool := e.symm ⟨x, hx⟩
  have hxs : (e s : ℝ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  let A : ℕ → Interval := fun i ↦ tree (i + 1) (bitPrefix s (i + 1)) ⟨i, by nlinarith⟩
  have hA_agree : ∀ (k : ℕ) (j : Fin (M * k)), A j.val = tree k (bitPrefix s k) j := fun k j ↦
    (le_total k (j.val + 1)).elim (fun h ↦ bobTree_prefix_eq α σ M s h j)
      (fun h ↦ (bobTree_prefix_eq α σ M s h ⟨j.val, by nlinarith⟩).symm)
  have hB_eq : ∀ (k m : ℕ) (hk : m < M * k),
      prefixBob σ (tree k (bitPrefix s k)) ⟨m, hk⟩ = playBob σ A m := fun k m _ ↦ by
    rw [prefixBob_apply, playBob_apply]; congr 1; funext j
    exact (hA_agree k ⟨j.val, by omega⟩).symm
  have hplay : IsLegalPlay α β (playBob σ A) A := by
    rw [isLegalPlay_iff]; refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [playBob_apply,
        show (fun j : Fin 0 ↦ A j.val) = Fin.elim0 from funext fun j ↦ Fin.elim0 j]
      exact ((isLegalBobStrategy_iff ..).mp hσleg).1
    · have hk : i < M * (i + 1) := by nlinarith
      have hm := ((isLegalAlicePrefix_iff ..).mp (htree_legal (i + 1) (bitPrefix s (i + 1)))).2.1
        ⟨i, hk⟩
      rwa [hB_eq (i + 1) i hk, ← hA_agree (i + 1) ⟨i, hk⟩] at hm
    · have hk : i + 1 < M * (i + 2) := by nlinarith
      have hm := ((isLegalAlicePrefix_iff ..).mp (htree_legal (i + 2) (bitPrefix s (i + 2)))).2.2
        ⟨i, by omega⟩ hk
      rwa [hB_eq (i + 2) (i + 1) hk, ← hA_agree (i + 2) ⟨i, by omega⟩] at hm
  have hnode_eq : ∀ k : ℕ, playBob σ A (M * k) = node k (bitPrefix s k) := fun k ↦ by
    rw [playBob_apply]; congr 1; funext j; exact hA_agree k j
  have hx_bob : x ∈ ⋂ i : ℕ, (playBob σ A i).toSet := Set.mem_iInter.mpr fun i ↦ by
    have hx_node : x ∈ (node i (bitPrefix s i)).toSet := hxs ▸ he s i
    rw [← hnode_eq i] at hx_node
    exact hplay.antitone_bob (Nat.le_mul_of_pos_left i hM) hx_node
  rw [← hplay.iInter_alice_eq_iInter_bob] at hx_bob
  exact Set.disjoint_left.mp (hσdisj A hplay) hx_bob

/-- Whenever `0 < α, β < 1` and `2 - 1 / α < β`, every `(α, β)`-losing set `T` has complement
containing a nonempty perfect Lebesgue-null nowhere-dense subset `P ⊆ Tᶜ`. -/
theorem exists_perfect_measure_zero_isNowhereDense_subset_compl_of_isLosing
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / α < β) (hlose : IsLosing α β T) :
    ∃ P : Set ℝ, P ⊆ Tᶜ ∧ Perfect P ∧ P.Nonempty ∧
      MeasureTheory.volume P = 0 ∧ IsNowhereDense P := by
  obtain ⟨σ, hσwin⟩ := (isLosing_iff ..).mp hlose
  obtain ⟨P, hPTc, _, _, hPerf, hne, _, hvol, hnd⟩ :=
    exists_cantor_null_nowhereDense_subset_compl_of_isWinningBobStrategy
      hα0 hα1 hβ0 hβ1 hgap hσwin
  exact ⟨P, hPTc, hPerf, hne, hvol, hnd⟩

end PerfectSubsets

/-! ### Countable and co-countable obstructions -/

section Obstructions

/-- No countable subset of `ℝ` is `(α, β, B₀)`-winning for any positive interval `B₀` when
`0 < α, β < 1` and `2 - 1 / β < α`. -/
theorem not_isWinningFrom_of_countable {α β : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / β < α) (hB₀ : IsPosInterval B₀) (hT : T.Countable) :
    ¬ IsWinningFrom α β B₀ T := fun hwin ↦ by
  obtain ⟨P, hPT, _, _, _, _, ⟨e⟩, _, _⟩ :=
    exists_cantor_null_nowhereDense_subset_of_isWinningFrom hα0 hα1 hβ0 hβ1 hgap hB₀ hwin
  exact not_countable_of_homeomorph_cantor e (hT.mono hPT)

/-- No countable subset of `ℝ` is `(α, β)`-winning when `0 < α, β < 1` and `2 - 1 / β < α`. -/
theorem not_isWinning_of_countable {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / β < α) (hT : T.Countable) : ¬ IsWinning α β T := fun hwin ↦ by
  have hB₀ : IsPosInterval ⟨0, 1⟩ := by rw [isPosInterval_iff, Interval.length_def]; norm_num
  exact not_isWinningFrom_of_countable hα0 hα1 hβ0 hβ1 hgap hB₀ hT
    ((isWinning_iff_forall_isWinningFrom.mp hwin) ⟨0, 1⟩ hB₀)

/-- No co-countable subset of `ℝ` is `(α, β)`-losing when `0 < α, β < 1` and `2 - 1 / α < β`. -/
theorem not_isLosing_of_countable_compl {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / α < β) (hTc : Tᶜ.Countable) : ¬ IsLosing α β T := fun hlose ↦ by
  obtain ⟨σ, hσwin⟩ := (isLosing_iff ..).mp hlose
  obtain ⟨P, hPTc, _, _, _, _, ⟨e⟩, _, _⟩ :=
    exists_cantor_null_nowhereDense_subset_compl_of_isWinningBobStrategy
      hα0 hα1 hβ0 hβ1 hgap hσwin
  exact not_countable_of_homeomorph_cantor e (hTc.mono hPTc)

/-- No countable subset of `ℝ` is `α`-winning for any `α ∈ (0, 1)`. -/
theorem not_isAlphaWinning_of_countable {α : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : T.Countable) : ¬ IsAlphaWinning α T := fun hwin ↦
  not_isWinning_of_countable hα0 hα1 (β := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num; exact hα0) hT
    (((isAlphaWinning_iff ..).mp hwin) (1 / 2) (by norm_num) (by norm_num))

/-- The rationals `Set.range ((↑) : ℚ → ℝ)` are not `(α, β)`-winning when `2 - 1 / β < α`. -/
theorem not_isWinning_range_ratCast {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hgap : 2 - 1 / β < α) :
    ¬ IsWinning α β (Set.range ((↑) : ℚ → ℝ)) :=
  not_isWinning_of_countable hα0 hα1 hβ0 hβ1 hgap (Set.countable_range _)

/-- The rationals `Set.range ((↑) : ℚ → ℝ)` are not `α`-winning for any `α ∈ (0, 1)`. -/
theorem not_isAlphaWinning_range_ratCast {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IsAlphaWinning α (Set.range ((↑) : ℚ → ℝ)) :=
  not_isAlphaWinning_of_countable hα0 hα1 (Set.countable_range _)

/-- The complement `{x}ᶜ` of a singleton is not `(α, β)`-losing when `2 - 1 / α < β`. -/
theorem not_isLosing_compl_singleton {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hgap : 2 - 1 / α < β) (x : ℝ) :
    ¬ IsLosing α β ({x}ᶜ : Set ℝ) :=
  not_isLosing_of_countable_compl hα0 hα1 hβ0 hβ1 hgap
    (by rw [compl_compl]; exact Set.countable_singleton x)

end Obstructions

end PaperLib.SchmidtGame
