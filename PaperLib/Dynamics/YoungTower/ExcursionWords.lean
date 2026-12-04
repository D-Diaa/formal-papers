module

public import PaperLib.Dynamics.YoungTower.LocalLDP
public import PaperLib.Dynamics.YoungTower.TiltedDifferentiability
public import PaperLib.Dynamics.YoungTower.TowerTransfer

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Excursion Time Identities, Word Combinatorics, and Harnack Cylinder Supermultiplicativity

Establishes discrete excursion-time identities on `YoungTower Rbar`, raw-measure projection and
base-slice lower bounds, finite-alphabet return-sum word combinatorics (`wordsExactLen`,
`wordsWithSum`), multi-step tilted cylinder weights (`cylWeight`), and Harnack supermultiplicativity
of restricted cylinder partition sums on roof-envelope sublevel sets under standard Lean axioms.

## Main declarations

- `Dynamics.excursion_time_eq`
- `Dynamics.exists_pos_lower_bound_of_supermul`
- `Dynamics.IsFullBranchGibbsMarkov.cylWeight`
- `Dynamics.IsFullBranchGibbsMarkov.tiltedFinCLM_pow_apply_eq_sum_words`
- `Dynamics.IsFullBranchGibbsMarkov.cylWeight_harnack_supermul`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

/-! ### Section 1: Excursion Time Identities and Raw Tower Measure Integrals -/

section ExcursionIdentities

lemma birkhoffSum_succ_left_aux {X : Type*} (T : X → X) (φ : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum T φ (n + 1) x = φ x + birkhoffSum T φ n (T x) := by
  induction n with
  | zero => simp [birkhoffSum_zero, birkhoffSum_one]
  | succ n ih =>
    rw [birkhoffSum_succ, Pi.add_apply, Function.comp_apply, ih, add_assoc,
      Function.iterate_succ_apply T n x]
    simp [birkhoffSum_succ]

lemma birkhoffSum_add_eq_aux {X : Type*} (T : X → X) (φ : X → ℝ) (m n : ℕ) (x : X) :
    birkhoffSum T φ (m + n) x = birkhoffSum T φ m x + birkhoffSum T φ n (T^[m] x) := by
  induction n with
  | zero => simp [birkhoffSum_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, birkhoffSum_succ, Pi.add_apply, Function.comp_apply, ih,
      birkhoffSum_succ, Pi.add_apply, Function.comp_apply, add_assoc, Nat.add_comm m n,
      Function.iterate_add_apply]

private lemma returnCount_add {X : Type*} (f : X → X) {R : X → ℕ} (hR : ∀ x, 1 ≤ R x)
    (a b : ℕ) (q : YoungTower R) :
    YoungTower.returnCount f hR (a + b) q =
      YoungTower.returnCount f hR a q +
        YoungTower.returnCount f hR b ((YoungTower.map f hR)^[a] q) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, YoungTower.returnCount_succ, ih, YoungTower.returnCount_succ, add_assoc,
      show a + b + 1 = (b + 1) + a by omega, Function.iterate_add_apply]

private lemma returnCount_roof_baseIncl {X : Type*} (f : X → X) {R : X → ℕ} (hR : ∀ x, 1 ≤ R x)
    (x : X) :
    YoungTower.returnCount f hR (R x) (YoungTower.baseIncl hR x) = 1 := by
  rw [YoungTower.returnCount_def]
  have hfilt : ((Finset.range (R x)).filter
      fun r ↦ ((YoungTower.map f hR)^[r + 1] (YoungTower.baseIncl hR x)).level = 0) =
      {R x - 1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hlv⟩
      by_contra hne
      have hlt : r + 1 < R x := by have := hR x; omega
      rw [YoungTower.map_iterate_of_lt f hR hlt, YoungTower.level_mk] at hlv
      omega
    · rintro rfl
      have h1 := hR x
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel h1, YoungTower.map_iterate_return, YoungTower.level_baseIncl]
  rw [hfilt, Finset.card_singleton]

/-- Exact discrete excursion-time identity on `YoungTower Rbar`:
`n + q.level = (∑ i ∈ Finset.range (returnCount n q), Rbar (fbar^[i] q.baseProj)) +
  ((map fbar hR1)^[n] q).level`. -/
theorem excursion_time_eq {Q : Type*} (fbar : Q → Q) {Rbar : Q → ℕ} (hR1 : ∀ y, 1 ≤ Rbar y)
    (n : ℕ) (q : YoungTower Rbar) :
    n + q.level =
      (∑ i ∈ Finset.range (YoungTower.returnCount fbar hR1 n q), Rbar (fbar^[i] q.baseProj)) +
        ((YoungTower.map fbar hR1)^[n] q).level := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [YoungTower.returnCount_succ, Function.iterate_succ_apply']
    set qn := (YoungTower.map fbar hR1)^[n] q
    have hbp : qn.baseProj = fbar^[YoungTower.returnCount fbar hR1 n q] q.baseProj :=
      YoungTower.baseProj_map_iterate fbar hR1 n q
    by_cases hlt : qn.level + 1 < Rbar qn.baseProj
    · rw [YoungTower.map_of_lt fbar hR1 hlt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      omega
    · have heq : qn.level + 1 = Rbar qn.baseProj := by have := qn.level_lt; omega
      rw [YoungTower.map_of_not_lt fbar hR1 hlt]
      simp only [YoungTower.level_baseIncl, ↓reduceIte, Finset.sum_range_succ, ← hbp, ← heq]
      omega

lemma map_iterate_and_returnCount_of_mem_wordPiece {Q J : Type*} (fbar : Q → Q)
    (P : J → Set Q) {Rbar : Q → ℕ} (hR1 : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ}
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) :
    ∀ (w : List J) {y : Q}, y ∈ wordPiece fbar P w →
      ((YoungTower.map fbar hR1)^[(w.map Rj).sum] (YoungTower.baseIncl hR1 y) =
          YoungTower.baseIncl hR1 (fbar^[w.length] y)) ∧
        YoungTower.returnCount fbar hR1 (w.map Rj).sum (YoungTower.baseIncl hR1 y) = w.length
  | [], _, _ => by simp
  | j :: u, y, ⟨hyP, hyu⟩ => by
    have hRy : Rbar y = Rj j := hRj_eq j y hyP
    rcases map_iterate_and_returnCount_of_mem_wordPiece fbar P hR1 hRj_eq u hyu with ⟨hmap_u, hrc_u⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, ← hRy]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm (Rbar y), Function.iterate_add_apply, YoungTower.map_iterate_return,
        hmap_u, Function.iterate_succ_apply]
    · rw [returnCount_add, returnCount_roof_baseIncl, YoungTower.map_iterate_return, hrc_u,
        Nat.add_comm]

private lemma lintegral_youngTower_rawMeasure {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {R : X → ℕ} (hRm : Measurable R)
    {f : YoungTower R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(YoungTower.rawMeasure μX R) = ∑' k : ℕ, ∫⁻ x in { x : X | k < R x },
      (fun x ↦ if h : k < R x then f ⟨x, k, h⟩ else 0) x ∂μX := by
  have hraw_eq : YoungTower.rawMeasure μX R =
      Measure.sum fun k : ℕ ↦ (μX.comap ((↑) : { x : X // k < R x } → X)).map
        fun x : { x : X // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [YoungTower.rawMeasure_apply hRm hS, Measure.sum_apply _ hS]
    refine tsum_congr fun k ↦ ?_
    have hkm : MeasurableSet { x : X | k < R x } := measurableSet_lt measurable_const hRm
    have hmi : Measurable (fun x : { x : X // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) :=
      YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
    rw [Measure.map_apply hmi hS, Measure.comap_apply ((↑) : { x : X // k < R x } → X)
      Subtype.coe_injective (fun _ hs ↦
        (MeasurableEmbedding.subtype_coe hkm).measurableSet_image' hs)
      μX (hmi hS)]
    refine congrArg μX (Set.ext fun x ↦ ?_)
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨x, hx, hxS, rfl⟩,
      fun ⟨y, hy, hyS, hyx⟩ ↦ ⟨hyx ▸ hy, by simpa [hyx] using hyS⟩⟩
  rw [hraw_eq, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  let g : X → ℝ≥0∞ := fun x ↦ if h : k < R x then f ⟨x, k, h⟩ else 0
  have hmi : Measurable (fun x : { x : X // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) :=
    YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
  have hEq : (fun y : { x : X // k < R x } ↦ f ⟨y.1, k, y.2⟩) = fun y ↦ g y.1 := by
    ext y; simp [g, y.2]
  rw [lintegral_map hf hmi, hEq]
  exact lintegral_subtype_comap (measurableSet_lt measurable_const hRm) g

lemma lintegral_rawMeasure_comp_baseProj {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {R : X → ℕ} (hRm : Measurable R) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : YoungTower R, g p.baseProj ∂(YoungTower.rawMeasure μX R) =
      ∫⁻ x : X, (R x : ℝ≥0∞) * g x ∂μX := by
  let fg : YoungTower R → ℝ≥0∞ := fun p ↦ g p.baseProj
  have hfg : Measurable fg := hg.comp YoungTower.measurable_baseProj
  change ∫⁻ p, fg p ∂(YoungTower.rawMeasure μX R) = ∫⁻ x : X, (R x : ℝ≥0∞) * g x ∂μX
  rw [lintegral_youngTower_rawMeasure hRm hfg]
  have hterm : ∀ k : ℕ,
      ∫⁻ x in { x : X | k < R x },
        (fun x ↦ if h : k < R x then fg ⟨x, k, h⟩ else 0) x ∂μX =
      ∫⁻ x : X, ({ y : X | k < R y }).indicator (fun y ↦ g y) x ∂μX := fun k ↦ by
    have hkm : MeasurableSet { x : X | k < R x } := measurableSet_lt measurable_const hRm
    rw [← lintegral_indicator hkm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : k < R x
    · simp only [hx, ↓reduceDIte, Set.indicator_of_mem, Set.mem_ofPred_eq]
      rfl
    · simp [hx]
  simp_rw [hterm]
  rw [← lintegral_tsum fun k ↦
    (hg.indicator (measurableSet_lt measurable_const hRm)).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hind : ∀ k : ℕ, ({ y : X | k < R y }).indicator (fun y ↦ g y) x =
      ({ y : X | k < R y }).indicator (1 : X → ℝ≥0∞) x * g x := fun k ↦ by
    by_cases hx : k < R x <;> simp [hx]
  simp_rw [hind, ENNReal.tsum_mul_right]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (R x)) fun k hk ↦ by
    have hk' : ¬ k < R x := by simpa [Finset.mem_range] using hk
    simp [hk']]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun k hk ↦ by
    simp [Finset.mem_range.mp hk]]
  simp

lemma lintegral_baseIncl_le_rawMeasure {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    {f : YoungTower R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : X, f (YoungTower.baseIncl hR x) ∂μX ≤
      ∫⁻ p : YoungTower R, f p ∂(YoungTower.rawMeasure μX R) := by
  rw [lintegral_youngTower_rawMeasure hRm hf]
  refine le_trans ?_ (le_tsum _ 0)
  have huniv : { x : X | 0 < R x } = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Nat.pos_of_ne_zero (by have := hR x; omega)
  rw [huniv, Measure.restrict_univ]
  refine (lintegral_congr fun x ↦ ?_).le
  have h0 : 0 < R x := hR x
  simp only [h0, ↓reduceDIte]
  rfl

lemma lintegral_roof_eq_ofReal_excur {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {R : X → ℕ} (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) :
    ∫⁻ x, (R x : ℝ≥0∞) ∂μX = ENNReal.ofReal (∫ x, (R x : ℝ) ∂μX) := by
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  simp [ENNReal.ofReal_natCast]

end ExcursionIdentities

/-! ### Section 2: Finite-Alphabet Word Combinatorics and Supermultiplicativity -/

section WordCombinatorics

/-- Finite set of words of exact length `m` over a finite alphabet `F : Finset J`. -/
def wordsExactLen {J : Type*} [DecidableEq J] (F : Finset J) : ℕ → Finset (List J)
  | 0 => {[]}
  | m + 1 => F.biUnion fun j ↦ (wordsExactLen F m).map ⟨List.cons j, List.cons_injective⟩

@[simp] lemma wordsExactLen_zero {J : Type*} [DecidableEq J] (F : Finset J) :
    wordsExactLen F 0 = {[]} := by
  rfl

lemma mem_wordsOfLength {J : Type*} [DecidableEq J] {F : Finset J} :
    ∀ {m : ℕ} {w : List J},
      w ∈ wordsExactLen F m ↔ w.length = m ∧ ∀ j ∈ w, j ∈ F
  | 0, w => by
    simp only [wordsExactLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun _ hj ↦ False.elim (List.not_mem_nil (h ▸ hj))⟩, fun h ↦ h.1⟩
  | m + 1, [] => by simp [wordsExactLen]
  | m + 1, j :: u => by
    simp only [wordsExactLen, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨j', hj', u', hu', rfl, rfl⟩
      exact ⟨(mem_wordsOfLength.mp hu').1, hj', (mem_wordsOfLength.mp hu').2⟩
    · rintro ⟨hlen, hj, hu⟩
      exact ⟨j, hj, u, mem_wordsOfLength.mpr ⟨hlen, hu⟩, rfl, rfl⟩

/-- Finite set of words in alphabet `F` whose return-time sum `(w.map Rj).sum` equals `N`. -/
def wordsWithSum {J : Type*} [DecidableEq J] (F : Finset J) (Rj : J → ℕ) (N : ℕ) :
    Finset (List J) :=
  (Finset.range (N + 1)).biUnion fun m ↦ (wordsExactLen F m).filter fun w ↦ (w.map Rj).sum = N

lemma length_le_sum_map {J : Type*} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) :
    ∀ w : List J, w.length ≤ (w.map Rj).sum
  | [] => le_rfl
  | j :: u => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := hRj1 j; have := length_le_sum_map hRj1 u; omega

private lemma sum_map_le_length_mul {J : Type*} {F : Finset J} {Rj : J → ℕ} {R_max : ℕ}
    (hF_max : ∀ j ∈ F, Rj j ≤ R_max) :
    ∀ {w : List J}, (∀ j ∈ w, j ∈ F) → (w.map Rj).sum ≤ w.length * R_max
  | [], _ => by simp
  | j :: u, hju => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have hj : Rj j ≤ R_max := hF_max j (hju j List.mem_cons_self)
    have hu := sum_map_le_length_mul hF_max fun j' hj' ↦ hju j' (List.mem_cons_of_mem j hj')
    omega

lemma mem_wordsWithSum {J : Type*} [DecidableEq J] {F : Finset J} {Rj : J → ℕ}
    (hRj1 : ∀ j, 1 ≤ Rj j) {N : ℕ} {w : List J} :
    w ∈ wordsWithSum F Rj N ↔ (∀ j ∈ w, j ∈ F) ∧ (w.map Rj).sum = N := by
  simp only [wordsWithSum, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    mem_wordsOfLength]
  constructor
  · rintro ⟨_, _, ⟨_, hwF⟩, hsum⟩
    exact ⟨hwF, hsum⟩
  · rintro ⟨hwF, hsum⟩
    exact ⟨w.length, Nat.lt_succ_of_le (hsum ▸ length_le_sum_map hRj1 w), ⟨rfl, hwF⟩, hsum⟩

lemma sum_wordsOfLength_le_sum_Icc_wordsWithSum {J : Type*} [DecidableEq J]
    {F : Finset J} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) {R_max : ℕ}
    (hF_max : ∀ j ∈ F, Rj j ≤ R_max) {m : ℕ} (hm1 : 1 ≤ m)
    {φ : List J → ℝ} (hφ0 : ∀ w, 0 ≤ φ w) :
    ∑ w ∈ wordsExactLen F m, φ w ≤
      ∑ N ∈ Finset.Icc 1 (m * R_max), ∑ w ∈ wordsWithSum F Rj N, φ w := by
  have hsub : wordsExactLen F m ⊆ (Finset.Icc 1 (m * R_max)).biUnion (wordsWithSum F Rj) := by
    intro w hw
    rcases mem_wordsOfLength.mp hw with ⟨hlen, hwF⟩
    refine Finset.mem_biUnion.mpr ⟨(w.map Rj).sum, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      (mem_wordsWithSum hRj1).mpr ⟨hwF, rfl⟩⟩
    · exact hm1.trans (hlen ▸ length_le_sum_map hRj1 w)
    · exact hlen ▸ sum_map_le_length_mul hF_max hwF
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (m * R_max)) : Set ℕ) (wordsWithSum F Rj) := by
    intro N₁ _ N₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne (((mem_wordsWithSum hRj1).mp hw₁).2.symm.trans ((mem_wordsWithSum hRj1).mp hw₂).2)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hφ0 _).trans_eq
    (Finset.sum_biUnion hdisj)

lemma word_eq_of_mem_wordPiece_and_sum_eq {Q J : Type*} {fbar : Q → Q} {P : J → Set Q}
    (hdisj : Pairwise (Disjoint on P)) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) :
    ∀ {w₁ w₂ : List J} {x : Q},
      x ∈ wordPiece fbar P w₁ → x ∈ wordPiece fbar P w₂ →
      (w₁.map Rj).sum = (w₂.map Rj).sum → w₁ = w₂
  | [], [], _, _, _, _ => rfl
  | [], j₂ :: u₂, _, _, _, hsum => by
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hsum
    have := hRj1 j₂; omega
  | j₁ :: u₁, [], _, _, _, hsum => by
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hsum
    have := hRj1 j₁; omega
  | j₁ :: u₁, j₂ :: u₂, _, ⟨hx₁, hfx₁⟩, ⟨hx₂, hfx₂⟩, hsum => by
    have hj : j₁ = j₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hx₁ hx₂
    subst hj
    simp only [List.map_cons, List.sum_cons] at hsum
    exact congrArg (List.cons j₁)
      (word_eq_of_mem_wordPiece_and_sum_eq hdisj hRj1 hfx₁ hfx₂ (by omega))

private lemma append_inj_of_sum_eq {J : Type*} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) :
    ∀ {w₁ w₂ v₁ v₂ : List J},
      w₁ ++ v₁ = w₂ ++ v₂ → (w₁.map Rj).sum = (w₂.map Rj).sum → w₁ = w₂ ∧ v₁ = v₂
  | [], [], _, _, heq, _ => ⟨rfl, heq⟩
  | [], j₂ :: u₂, _, _, _, hsum => by
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hsum
    have := hRj1 j₂; omega
  | j₁ :: u₁, [], _, _, _, hsum => by
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hsum
    have := hRj1 j₁; omega
  | j₁ :: u₁, j₂ :: u₂, v₁, v₂, heq, hsum => by
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, htail⟩
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases append_inj_of_sum_eq hRj1 htail (by omega) with ⟨hu, hv⟩
    exact ⟨congrArg (List.cons j₁) hu, hv⟩

lemma sum_product_append_le_wordsWithSum {J : Type*} [DecidableEq J]
    {F : Finset J} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (N₁ N₂ : ℕ)
    {φ : List J → ℝ} (hφ0 : ∀ w, 0 ≤ φ w) :
    (∑ w₁ ∈ wordsWithSum F Rj N₁, ∑ w₂ ∈ wordsWithSum F Rj N₂, φ (w₁ ++ w₂)) ≤
      ∑ w ∈ wordsWithSum F Rj (N₁ + N₂), φ w := by
  let S_prod := wordsWithSum F Rj N₁ ×ˢ wordsWithSum F Rj N₂
  have hinj : Set.InjOn (fun p : List J × List J ↦ p.1 ++ p.2)
      (↑S_prod : Set (List J × List J)) := by
    rintro ⟨w₁, v₁⟩ hw₁ ⟨w₂, v₂⟩ hw₂ heq
    have hs₁ := ((mem_wordsWithSum hRj1).mp (Finset.mem_product.mp hw₁).1).2
    have hs₂ := ((mem_wordsWithSum hRj1).mp (Finset.mem_product.mp hw₂).1).2
    rcases append_inj_of_sum_eq hRj1 heq (hs₁.trans hs₂.symm) with ⟨rfl, rfl⟩
    rfl
  have hsub : S_prod.image (fun p : List J × List J ↦ p.1 ++ p.2) ⊆
      wordsWithSum F Rj (N₁ + N₂) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨w₁, w₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hw₁, hw₂⟩
    rcases (mem_wordsWithSum hRj1).mp hw₁ with ⟨hF₁, hs₁⟩
    rcases (mem_wordsWithSum hRj1).mp hw₂ with ⟨hF₂, hs₂⟩
    refine (mem_wordsWithSum hRj1).mpr ⟨fun j hj ↦ ?_, ?_⟩
    · exact (List.mem_append.mp hj).elim (hF₁ j) (hF₂ j)
    · rw [List.map_append, List.sum_append, hs₁, hs₂]
  rw [← Finset.sum_product', ← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hφ0 _

private lemma sq_le_two_pow_add_two : ∀ k : ℕ, k * k ≤ 2 ^ (k + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have ih := sq_le_two_pow_add_two (k + 3)
    have hk0 : 0 ≤ k * k := Nat.zero_le _
    have h1 : (k + 4) * (k + 4) ≤ 2 * ((k + 3) * (k + 3)) := by
      calc (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
        _ ≤ 2 * (k * k) + 12 * k + 18 := by omega
        _ = 2 * ((k + 3) * (k + 3)) := by ring
    calc (k + 4) * (k + 4) ≤ 2 * ((k + 3) * (k + 3)) := h1
      _ ≤ 2 * 2 ^ (k + 5) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 6) := by rw [← pow_succ']

lemma exists_linear_le_two_pow (B : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ B * (k : ℝ) ≤ (2 : ℝ) ^ k := by
  set B' : ℝ := max B 1
  set k : ℕ := max 1 (Nat.ceil (4 * B') + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_ge : 4 * B' ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (4 * B') : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _)
    exact (Nat.le_ceil _).trans h1
  refine ⟨k, hk1, ?_⟩
  have hsq : ((k * k : ℕ) : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by
    exact_mod_cast sq_le_two_pow_add_two k
  push_cast at hsq
  rw [pow_add] at hsq
  norm_num at hsq
  have hBB' : B ≤ B' := le_max_left _ _
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc B * (k : ℝ) ≤ B' * (k : ℝ) := mul_le_mul_of_nonneg_right hBB' hk_nn
    _ ≤ ((k : ℝ) / 4) * (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hk_nn
    _ = ((k : ℝ) * (k : ℝ)) / 4 := by ring
    _ ≤ (2 : ℝ) ^ k := by linarith

/-- Uniform positive lower bound above `N_gcd` from Harnack supermultiplicativity
`c_har * Z a * Z b ≤ Z (a + b)` once `1 ≤ c_har * Z N₁` (`N₁ ≥ 1`) and `Z r > 0` for `r ≥ N_gcd`. -/
theorem exists_pos_lower_bound_of_supermul {Z : ℕ → ℝ} {c_har : ℝ} (_hc_har : 0 < c_har)
    {N₁ N_gcd : ℕ} (hN₁ : 1 ≤ N₁) (hZN₁ : 1 ≤ c_har * Z N₁)
    (hZ_pos : ∀ r : ℕ, N_gcd ≤ r → 0 < Z r)
    (hsuper : ∀ a b : ℕ, c_har * Z a * Z b ≤ Z (a + b)) :
    ∃ c₀ > 0, ∀ n : ℕ, N_gcd ≤ n → c₀ ≤ Z n := by
  let S_base := Finset.Ico N_gcd (N_gcd + N₁)
  have hS_ne : S_base.Nonempty := ⟨N_gcd, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  set c₀ : ℝ := S_base.inf' hS_ne Z
  have hc₀_pos : 0 < c₀ :=
    (Finset.lt_inf'_iff hS_ne).mpr fun r hr ↦ hZ_pos r (Finset.mem_Ico.mp hr).1
  have hstep_q : ∀ (q rem : ℕ), rem < N₁ → c₀ ≤ Z (N_gcd + rem + q * N₁) := by
    intro q; induction q with
    | zero =>
      intro rem hrem
      rw [Nat.zero_mul, Nat.add_zero]
      exact Finset.inf'_le Z (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    | succ q ih =>
      intro rem hrem
      have hih := ih rem hrem
      have hZ_nn : 0 ≤ Z (N_gcd + rem + q * N₁) := hc₀_pos.le.trans hih
      rw [show N_gcd + rem + (q + 1) * N₁ = N₁ + (N_gcd + rem + q * N₁) by ring]
      calc c₀ = 1 * c₀ := (one_mul c₀).symm
        _ ≤ (c_har * Z N₁) * Z (N_gcd + rem + q * N₁) :=
            mul_le_mul hZN₁ hih hc₀_pos.le (zero_le_one.trans hZN₁)
        _ ≤ Z (N₁ + (N_gcd + rem + q * N₁)) := hsuper N₁ (N_gcd + rem + q * N₁)
  refine ⟨c₀, hc₀_pos, fun n hn ↦ ?_⟩
  set d := n - N_gcd
  have hrem : d % N₁ < N₁ := Nat.mod_lt d hN₁
  have hn_eq : n = N_gcd + d % N₁ + (d / N₁) * N₁ := by
    have hdiv := Nat.div_add_mod d N₁
    have hmul := Nat.mul_comm N₁ (d / N₁)
    omega
  rw [hn_eq]
  exact hstep_q (d / N₁) (d % N₁) hrem

end WordCombinatorics

/-! ### Section 3: Cylinder Tilted Weights and Harnack Supermultiplicativity on `S_cut` -/

section CylinderHarnack

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

/-- Multi-step tilted cylinder weight `J_*(w, z) * exp(t * S_{|w|} Φbar (g_w z) - s * ∑ Rj)`. -/
noncomputable def cylWeight (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rj : J → ℕ) (Φbar : Q → ℝ) (t s : ℝ) (w : List J) (z : Q) : ℝ :=
  h.normWordWeight w z *
    Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w z) - s * ((w.map Rj).sum : ℝ))

lemma cylWeight_def (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rj : J → ℕ) (Φbar : Q → ℝ) (t s : ℝ) (w : List J) (z : Q) :
    h.cylWeight Rj Φbar t s w z =
      h.normWordWeight w z *
        Real.exp
          (t * birkhoffSum fbar Φbar w.length (h.wordBranch w z) - s * ((w.map Rj).sum : ℝ)) := by
  rfl

lemma cylWeight_nonneg (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rj : J → ℕ) (Φbar : Q → ℝ) (t s : ℝ) (w : List J) (z : Q) :
    0 ≤ h.cylWeight Rj Φbar t s w z :=
  mul_nonneg (h.normWordWeight_pos w z).le (Real.exp_pos _).le

lemma measurable_cylWeight (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rj : J → ℕ) {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (t s : ℝ) (w : List J) :
    Measurable (h.cylWeight Rj Φbar t s w) := by
  have hb_m : Measurable (birkhoffSum fbar Φbar w.length) := by
    unfold birkhoffSum
    exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
  exact (h.measurable_normWordWeight w).mul
    (Real.measurable_exp.comp
      (((hb_m.comp (h.measurable_wordBranch w)).const_mul t).sub measurable_const))

lemma cylWeight_append (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rj : J → ℕ) (Φbar : Q → ℝ) (t s : ℝ) (w₁ w₂ : List J) (z : Q) :
    h.cylWeight Rj Φbar t s (w₁ ++ w₂) z =
      h.cylWeight Rj Φbar t s w₁ (h.wordBranch w₂ z) * h.cylWeight Rj Φbar t s w₂ z := by
  dsimp only [cylWeight]
  rw [h.normWordWeight_append, List.length_append, birkhoffSum_add_eq_aux,
    h.wordBranch_append, h.iterate_wordBranch, List.map_append, List.sum_append, Nat.cast_add]
  have hexp :
      Real.exp (t * (birkhoffSum fbar Φbar w₁.length (h.wordBranch w₁ (h.wordBranch w₂ z)) +
          birkhoffSum fbar Φbar w₂.length (h.wordBranch w₂ z)) -
        s * (((w₁.map Rj).sum : ℝ) + ((w₂.map Rj).sum : ℝ))) =
      Real.exp (t * birkhoffSum fbar Φbar w₁.length (h.wordBranch w₁ (h.wordBranch w₂ z)) -
          s * ((w₁.map Rj).sum : ℝ)) *
        Real.exp (t * birkhoffSum fbar Φbar w₂.length (h.wordBranch w₂ z) -
          s * ((w₂.map Rj).sum : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Word-sum expansion of iterates `(tiltedFinCLM F (t, s) ^ m_it) v z`. -/
theorem tiltedFinCLM_pow_apply_eq_sum_words [DecidableEq J]
    (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    (F : Finset J) {t s : ℝ} (ht_dom : |t| * C₀ ≤ α * (1 - ρ) / 2) :
    ∀ (m_it : ℕ)
      (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
      (z : GoodRoofSet fbar Rbar ρ),
      ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F (t, s) ^ m_it) v) z =
        ∑ w ∈ wordsExactLen F m_it,
          h.cylWeight Rj Φbar t s w z.1 *
            v ⟨h.wordBranch w z.1, (h.wordBranch_mem_goodRoofSet_iff hρ0 w z.1).mpr z.2⟩
  | 0, v, z => by
    simp [wordsExactLen, cylWeight, birkhoffSum_zero]
  | m_it + 1, v, z => by
    let L_F := h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F (t, s)
    have hstep : ((L_F ^ (m_it + 1)) v) z = ((L_F ^ m_it) (L_F v)) z := by
      rw [pow_succ, clm_mul_apply]
    rw [hstep,
      h.tiltedFinCLM_pow_apply_eq_sum_words hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hΦ F ht_dom
        m_it (L_F v) z]
    have hexp_w : ∀ w ∈ wordsExactLen F m_it,
        h.cylWeight Rj Φbar t s w z.1 *
          (L_F v) ⟨h.wordBranch w z.1, (h.wordBranch_mem_goodRoofSet_iff hρ0 w z.1).mpr z.2⟩ =
        ∑ j ∈ F, h.cylWeight Rj Φbar t s (j :: w) z.1 *
          v ⟨h.wordBranch (j :: w) z.1,
            (h.wordBranch_mem_goodRoofSet_iff hρ0 (j :: w) z.1).mpr z.2⟩ := fun w _ ↦ by
      rw [h.tiltedFinCLM_apply hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hΦ F ht_dom v _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cylWeight]
      have hwb : h.inverseBranch j (h.wordBranch w z.1) = h.wordBranch (j :: w) z.1 := rfl
      have hfb : fbar (h.wordBranch (j :: w) z.1) = h.wordBranch w z.1 :=
        h.apply_inverseBranch j (h.wordBranch w z.1)
      have hbs : birkhoffSum fbar Φbar (j :: w).length (h.wordBranch (j :: w) z.1) =
          Φbar (h.wordBranch (j :: w) z.1) +
            birkhoffSum fbar Φbar w.length (h.wordBranch w z.1) := by
        rw [List.length_cons, birkhoffSum_succ_left_aux, hfb]
      rw [h.normWordWeight_cons, hbs, List.map_cons, List.sum_cons, Nat.cast_add]
      have hexp_combine :
          Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w z.1) -
              s * ((w.map Rj).sum : ℝ)) *
            Real.exp (t * Φbar (h.wordBranch (j :: w) z.1) - s * (Rj j : ℝ)) =
          Real.exp (t * (Φbar (h.wordBranch (j :: w) z.1) +
              birkhoffSum fbar Φbar w.length (h.wordBranch w z.1)) -
            s * ((Rj j : ℝ) + ((w.map Rj).sum : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hv_eq : v ⟨h.inverseBranch j (h.wordBranch w z.1),
          (h.inverseBranch_mem_goodRoofSet_iff hρ0 j (h.wordBranch w z.1)).mpr
            ((h.wordBranch_mem_goodRoofSet_iff hρ0 w z.1).mpr z.2)⟩ =
          v ⟨h.wordBranch (j :: w) z.1,
            (h.wordBranch_mem_goodRoofSet_iff hρ0 (j :: w) z.1).mpr z.2⟩ := rfl
      have hΦ_eq : Φbar (h.inverseBranch j (h.wordBranch w z.1)) =
          Φbar (h.wordBranch (j :: w) z.1) := congrArg Φbar hwb
      rw [hv_eq, hΦ_eq]
      calc h.normWordWeight w z.1 *
              Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w z.1) -
                s * ((w.map Rj).sum : ℝ)) *
              (h.normWeight j (h.wordBranch w z.1) *
                Real.exp (t * Φbar (h.wordBranch (j :: w) z.1) - s * (Rj j : ℝ)) *
                v ⟨h.wordBranch (j :: w) z.1, _⟩)
        _ = (h.normWeight j (h.wordBranch w z.1) * h.normWordWeight w z.1) *
              (Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w z.1) -
                  s * ((w.map Rj).sum : ℝ)) *
                Real.exp (t * Φbar (h.wordBranch (j :: w) z.1) - s * (Rj j : ℝ))) *
              v ⟨h.wordBranch (j :: w) z.1, _⟩ := by ring
        _ = _ := by rw [hexp_combine]
    rw [Finset.sum_congr rfl hexp_w, Finset.sum_comm]
    simp only [wordsExactLen]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_map]; rfl
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases Finset.mem_map.mp hu₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp hu₂ with ⟨w₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma abs_birkhoffSum_wordBranch_le (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} {ρ γ C₀ : ℝ}
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {F : Finset J} {R_max : ℕ} (hF_max : ∀ j ∈ F, Rj j ≤ R_max)
    {V_cut : ℝ}
    (hScut_inv : ∀ w : List J, (∀ j ∈ w, j ∈ F) →
      ∀ z : Q, z ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ z ≤ V_cut →
        h.wordBranch w z ∈ GoodRoofSet fbar Rbar ρ ∧
          roofEnvelope fbar Rbar ρ (h.wordBranch w z) ≤ V_cut) :
    ∀ (w : List J), (∀ j ∈ w, j ∈ F) →
      ∀ {z : Q}, (z ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ z ≤ V_cut) →
        |birkhoffSum fbar Φbar w.length (h.wordBranch w z)| ≤
          (w.length : ℝ) * (C₀ * ((R_max : ℝ) + V_cut))
  | [], _, _, _ => by simp [birkhoffSum_zero]
  | j :: u, hwu, z, hz => by
    have hjF : j ∈ F := hwu j List.mem_cons_self
    have huF : ∀ j' ∈ u, j' ∈ F := fun j' hj' ↦ hwu j' (List.mem_cons_of_mem j hj')
    have hz' := hScut_inv u huF z hz
    have ih := h.abs_birkhoffSum_wordBranch_le hΦ hF_max hScut_inv u huF hz
    have hRj_le : (Rj j : ℝ) ≤ (R_max : ℝ) := by exact_mod_cast hF_max j hjF
    have hhead : |Φbar (h.inverseBranch j (h.wordBranch u z))| ≤ C₀ * ((R_max : ℝ) + V_cut) :=
      (hΦ.2.1 j ⟨_, hz'.1⟩).trans (mul_le_mul_of_nonneg_left (add_le_add hRj_le hz'.2) hΦ.1.le)
    simp only [List.length_cons, birkhoffSum_succ_left_aux, wordBranch_cons,
      h.apply_inverseBranch j, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add hhead ih).trans_eq (by ring))

private lemma abs_birkhoffSum_wordBranch_sub_le (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ}
    {ρ γ C₀ : ℝ} (hγ0 : 0 < γ)
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {F : Finset J} {R_max : ℕ} (hF_max : ∀ j ∈ F, Rj j ≤ R_max)
    {V_cut : ℝ}
    (hScut_inv : ∀ w : List J, (∀ j ∈ w, j ∈ F) →
      ∀ z : Q, z ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ z ≤ V_cut →
        h.wordBranch w z ∈ GoodRoofSet fbar Rbar ρ ∧
          roofEnvelope fbar Rbar ρ (h.wordBranch w z) ≤ V_cut) :
    ∀ (w : List J), (∀ j ∈ w, j ∈ F) →
      ∀ {a b : Q},
        (a ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ a ≤ V_cut) →
        (b ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ b ≤ V_cut) →
        |birkhoffSum fbar Φbar w.length (h.wordBranch w a) -
            birkhoffSum fbar Φbar w.length (h.wordBranch w b)| ≤
          C₀ * ((R_max : ℝ) + V_cut) * (∑ k ∈ Finset.range w.length, (β₁ ^ γ) ^ k) * dist a b ^ γ
  | [], _, _, _, _, _ => by simp [birkhoffSum_zero]
  | j :: u, hwu, a, b, ha, hb => by
    have hjF : j ∈ F := hwu j List.mem_cons_self
    have huF : ∀ j' ∈ u, j' ∈ F := fun j' hj' ↦ hwu j' (List.mem_cons_of_mem j hj')
    have ha' := hScut_inv u huF a ha
    have hb' := hScut_inv u huF b hb
    have ih := h.abs_birkhoffSum_wordBranch_sub_le hγ0 hΦ hF_max hScut_inv u huF ha hb
    have hRj_le : (Rj j : ℝ) ≤ (R_max : ℝ) := by exact_mod_cast hF_max j hjF
    have hhead : |Φbar (h.inverseBranch j (h.wordBranch u a)) -
          Φbar (h.inverseBranch j (h.wordBranch u b))| ≤
        C₀ * ((R_max : ℝ) + V_cut) * (β₁ ^ γ) ^ u.length * dist a b ^ γ := by
      have hdist_u : dist (h.wordBranch u a) (h.wordBranch u b) ^ γ =
          (β₁ ^ γ) ^ u.length * dist a b ^ γ := by
        rw [h.dist_wordBranch u a b,
          Real.mul_rpow (pow_nonneg h.beta_pos.le u.length) dist_nonneg,
          ← Real.rpow_natCast (β₁ ^ γ), ← Real.rpow_mul h.beta_pos.le,
          mul_comm γ (u.length : ℝ), Real.rpow_mul h.beta_pos.le, Real.rpow_natCast]
      rcases le_total (roofEnvelope fbar Rbar ρ (h.wordBranch u a))
        (roofEnvelope fbar Rbar ρ (h.wordBranch u b)) with hVab | hVba
      · calc |Φbar (h.inverseBranch j (h.wordBranch u a)) -
                Φbar (h.inverseBranch j (h.wordBranch u b))|
          _ ≤ C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ (h.wordBranch u b)) *
                dist (h.wordBranch u a) (h.wordBranch u b) ^ γ :=
              hΦ.2.2 j ⟨_, ha'.1⟩ ⟨_, hb'.1⟩ hVab
          _ ≤ C₀ * ((R_max : ℝ) + V_cut) * dist (h.wordBranch u a) (h.wordBranch u b) ^ γ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (add_le_add hRj_le hb'.2) hΦ.1.le)
                (Real.rpow_nonneg dist_nonneg γ)
          _ = C₀ * ((R_max : ℝ) + V_cut) * (β₁ ^ γ) ^ u.length * dist a b ^ γ := by
              rw [hdist_u]; ring
      · rw [abs_sub_comm, dist_comm a b]
        calc |Φbar (h.inverseBranch j (h.wordBranch u b)) -
                Φbar (h.inverseBranch j (h.wordBranch u a))|
          _ ≤ C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ (h.wordBranch u a)) *
                dist (h.wordBranch u b) (h.wordBranch u a) ^ γ :=
              hΦ.2.2 j ⟨_, hb'.1⟩ ⟨_, ha'.1⟩ hVba
          _ ≤ C₀ * ((R_max : ℝ) + V_cut) * dist (h.wordBranch u b) (h.wordBranch u a) ^ γ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (add_le_add hRj_le ha'.2) hΦ.1.le)
                (Real.rpow_nonneg dist_nonneg γ)
          _ = C₀ * ((R_max : ℝ) + V_cut) * (β₁ ^ γ) ^ u.length * dist b a ^ γ := by
              rw [dist_comm (h.wordBranch u b), dist_comm b a, hdist_u]; ring
    simp only [List.length_cons, birkhoffSum_succ_left_aux, wordBranch_cons,
      h.apply_inverseBranch j, Finset.sum_range_succ]
    rw [show (Φbar (h.inverseBranch j (h.wordBranch u a)) +
          birkhoffSum fbar Φbar u.length (h.wordBranch u a)) -
        (Φbar (h.inverseBranch j (h.wordBranch u b)) +
          birkhoffSum fbar Φbar u.length (h.wordBranch u b)) =
      (Φbar (h.inverseBranch j (h.wordBranch u a)) -
        Φbar (h.inverseBranch j (h.wordBranch u b))) +
      (birkhoffSum fbar Φbar u.length (h.wordBranch u a) -
        birkhoffSum fbar Φbar u.length (h.wordBranch u b)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hhead ih).trans_eq (by ring))

/-- Integrability, positivity, and Harnack supermultiplicativity of restricted cylinder partition
sums `Z N = ∑ w ∈ wordsWithSum F Rj N, ∫ z in S_cut, cylWeight w z ∂νbar` on a forward-invariant
roof-envelope sublevel set `S_cut` with `νbar.real S_cut ≥ 1 / 2`. -/
theorem cylWeight_harnack_supermul [DecidableEq J]
    (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    {ρ γ C₀ : ℝ} (hγ0 : 0 < γ)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {F : Finset J} {R_max : ℕ} (hF_max : ∀ j ∈ F, Rj j ≤ R_max)
    {V_cut : ℝ} (hVcut_pos : 0 < V_cut)
    (hScut_mass : (1 / 2 : ℝ) ≤
      νbar.real { z : Q | z ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ z ≤ V_cut })
    (hScut_word : ∀ w : List J, (∀ j ∈ w, j ∈ F) →
      ∀ z : Q, z ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ z ≤ V_cut →
        h.wordBranch w z ∈ GoodRoofSet fbar Rbar ρ ∧
          roofEnvelope fbar Rbar ρ (h.wordBranch w z) ≤ V_cut)
    (t s : ℝ) :
    let S_cut := { z : Q | z ∈ GoodRoofSet fbar Rbar ρ ∧ roofEnvelope fbar Rbar ρ z ≤ V_cut }
    let Z : ℕ → ℝ := fun N ↦
      ∑ w ∈ wordsWithSum F Rj N, ∫ z in S_cut, h.cylWeight Rj Φbar t s w z ∂νbar
    (∀ w : List J, (∀ j ∈ w, j ∈ F) → IntegrableOn (h.cylWeight Rj Φbar t s w) S_cut νbar) ∧
    (∀ w : List J, (∀ j ∈ w, j ∈ F) → 0 < ∫ z in S_cut, h.cylWeight Rj Φbar t s w z ∂νbar) ∧
    ∃ c_har > 0, ∀ a b : ℕ, c_har * Z a * Z b ≤ Z (a + b) := by
  intro S_cut Z
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  have hScut_m : MeasurableSet S_cut :=
    (measurableSet_goodRoofSet h.measurable_f hRm ρ).inter
      (measurableSet_le (measurable_roofEnvelope h.measurable_f hRm ρ) measurable_const)
  have hScut_le1 : νbar.real S_cut ≤ 1 :=
    (measureReal_mono (Set.subset_univ S_cut)).trans_eq (by simp)
  obtain ⟨cW, hcW, hw_b⟩ := h.normWordWeight_bounds
  rcases h.nonempty_space with ⟨y₀⟩
  have hcyl_int : ∀ w : List J, (∀ j ∈ w, j ∈ F) →
      IntegrableOn (h.cylWeight Rj Φbar t s w) S_cut νbar := fun w hwF ↦ by
    set E_hi : ℝ := cW⁻¹ * Real.exp
      (|t| * ((w.length : ℝ) * (C₀ * ((R_max : ℝ) + V_cut))) + |s| * ((w.map Rj).sum : ℝ))
    refine Integrable.of_bound (h.measurable_cylWeight Rj hΦm t s w).aestronglyMeasurable E_hi ?_
    rw [ae_restrict_iff' hScut_m]
    refine ae_of_all _ fun z hz ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h.cylWeight_nonneg Rj Φbar t s w z)]
    have hw_le1 : h.normWordWeight w z ≤ cW⁻¹ :=
      (hw_b w z).2.trans (mul_le_of_le_one_right (inv_nonneg.mpr hcW.le)
        ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp)))
    have hbs := h.abs_birkhoffSum_wordBranch_le hΦ hF_max hScut_word w hwF hz
    have hexp_le : t * birkhoffSum fbar Φbar w.length (h.wordBranch w z) -
        s * ((w.map Rj).sum : ℝ) ≤
        |t| * ((w.length : ℝ) * (C₀ * ((R_max : ℝ) + V_cut))) + |s| * ((w.map Rj).sum : ℝ) := by
      have h1 := (le_abs_self (t * birkhoffSum fbar Φbar w.length (h.wordBranch w z))).trans
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hbs (abs_nonneg t)))
      have h2 := (le_abs_self (-s * ((w.map Rj).sum : ℝ))).trans_eq
        (by rw [abs_mul, abs_neg, Nat.abs_cast])
      linarith
    exact mul_le_mul hw_le1 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
  have hcyl_pos : ∀ w : List J, (∀ j ∈ w, j ∈ F) →
      0 < ∫ z in S_cut, h.cylWeight Rj Φbar t s w z ∂νbar := fun w hwF ↦ by
    have hnu_pos : 0 < νbar.real (wordPiece fbar P w) := by
      have h0 := (h.normWordWeight_pos w y₀).trans_le (hw_b w y₀).2
      nlinarith [inv_pos.mpr hcW]
    set c_lo : ℝ := cW * νbar.real (wordPiece fbar P w) * Real.exp
      (-(|t| * ((w.length : ℝ) * (C₀ * ((R_max : ℝ) + V_cut))) + |s| * ((w.map Rj).sum : ℝ)))
    have hclo_pos : 0 < c_lo := by positivity
    have hconst_int : ∫ _z in S_cut, c_lo ∂νbar = νbar.real S_cut * c_lo := by
      rw [setIntegral_const, smul_eq_mul]
    have hle : ∫ _z in S_cut, c_lo ∂νbar ≤ ∫ z in S_cut, h.cylWeight Rj Φbar t s w z ∂νbar :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top νbar S_cut))
        (hcyl_int w hwF) hScut_m fun z hz ↦ by
          have hbs := h.abs_birkhoffSum_wordBranch_le hΦ hF_max hScut_word w hwF hz
          have h1 := (le_abs_self (-(t * birkhoffSum fbar Φbar w.length (h.wordBranch w z)))).trans
            ((abs_neg _).trans_le
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hbs (abs_nonneg t))))
          have h2 := (le_abs_self (s * ((w.map Rj).sum : ℝ))).trans_eq
            (by rw [abs_mul, Nat.abs_cast])
          have hexp_ge :
              -(|t| * ((w.length : ℝ) * (C₀ * ((R_max : ℝ) + V_cut))) +
                  |s| * ((w.map Rj).sum : ℝ)) ≤
                t * birkhoffSum fbar Φbar w.length (h.wordBranch w z) -
                  s * ((w.map Rj).sum : ℝ) := by linarith
          exact mul_le_mul (hw_b w z).1 (Real.exp_le_exp.mpr hexp_ge)
            (Real.exp_pos _).le (h.normWordWeight_pos w z).le
    rw [hconst_int] at hle
    nlinarith
  have hβγ_pos : 0 < β₁ ^ γ := Real.rpow_pos_of_pos h.beta_pos γ
  have hβγ_lt1 : β₁ ^ γ < 1 := Real.rpow_lt_one h.beta_pos.le h.beta_lt_one hγ0
  have h1_sub_βγ : 0 < 1 - β₁ ^ γ := sub_pos.mpr hβγ_lt1
  set D_Φ : ℝ := C₀ * ((R_max : ℝ) + V_cut) * (1 - β₁ ^ γ)⁻¹
  have hDΦ_nn : 0 ≤ D_Φ := by have := hΦ.1.le; positivity
  set c_har : ℝ := cW ^ 2 * Real.exp (-(|t| * D_Φ))
  have hchar_pos : 0 < c_har := by positivity
  refine ⟨hcyl_int, hcyl_pos, c_har, hchar_pos, fun N₁ N₂ ↦ ?_⟩
  have hhar_pt : ∀ w : List J, (∀ j ∈ w, j ∈ F) → ∀ a ∈ S_cut, ∀ b ∈ S_cut,
      c_har * h.cylWeight Rj Φbar t s w b ≤ h.cylWeight Rj Φbar t s w a :=
      fun w hwF a ha b hb ↦ by
    have hW_ratio : cW ^ 2 * h.normWordWeight w b ≤ h.normWordWeight w a := by
      have h1 := (hw_b w b).2
      have h2 := (hw_b w a).1
      have hmul : cW ^ 2 * (cW⁻¹ * νbar.real (wordPiece fbar P w)) =
          cW * νbar.real (wordPiece fbar P w) := by field_simp [hcW.ne']
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg cW)).trans (hmul.trans_le h2)
    have hsum_geom : ∑ k ∈ Finset.range w.length, (β₁ ^ γ) ^ k ≤ (1 - β₁ ^ γ)⁻¹ :=
      sum_le_hasSum (Finset.range w.length) (fun _ _ ↦ pow_nonneg hβγ_pos.le _)
        (hasSum_geometric_of_lt_one hβγ_pos.le hβγ_lt1)
    have hdist_γ : dist a b ^ γ ≤ 1 := Real.rpow_le_one dist_nonneg (h.dist_le_one a b) hγ0.le
    have hdiff : |birkhoffSum fbar Φbar w.length (h.wordBranch w a) -
        birkhoffSum fbar Φbar w.length (h.wordBranch w b)| ≤ D_Φ := by
      refine (h.abs_birkhoffSum_wordBranch_sub_le hγ0 hΦ hF_max hScut_word w hwF ha hb).trans ?_
      dsimp only [D_Φ]
      have hCR_nn : 0 ≤ C₀ * ((R_max : ℝ) + V_cut) := by have := hΦ.1.le; positivity
      calc C₀ * ((R_max : ℝ) + V_cut) * (∑ k ∈ Finset.range w.length, (β₁ ^ γ) ^ k) * dist a b ^ γ
        _ ≤ C₀ * ((R_max : ℝ) + V_cut) * (1 - β₁ ^ γ)⁻¹ * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hsum_geom hCR_nn)
              hdist_γ (Real.rpow_nonneg dist_nonneg γ) (by positivity)
        _ = C₀ * ((R_max : ℝ) + V_cut) * (1 - β₁ ^ γ)⁻¹ := mul_one _
    have hexp_diff : Real.exp (-(|t| * D_Φ)) *
        Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w b) -
          s * ((w.map Rj).sum : ℝ)) ≤
        Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w a) -
          s * ((w.map Rj).sum : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : t * (birkhoffSum fbar Φbar w.length (h.wordBranch w b) -
          birkhoffSum fbar Φbar w.length (h.wordBranch w a)) ≤ |t| * D_Φ :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg t)))
      linarith
    dsimp only [c_har, cylWeight]
    calc cW ^ 2 * Real.exp (-(|t| * D_Φ)) *
          (h.normWordWeight w b *
            Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w b) -
              s * ((w.map Rj).sum : ℝ)))
      _ = (cW ^ 2 * h.normWordWeight w b) *
            (Real.exp (-(|t| * D_Φ)) *
              Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w b) -
                s * ((w.map Rj).sum : ℝ))) := by ring
      _ ≤ h.normWordWeight w a *
            Real.exp (t * birkhoffSum fbar Φbar w.length (h.wordBranch w a) -
              s * ((w.map Rj).sum : ℝ)) :=
          mul_le_mul hW_ratio hexp_diff (by positivity) (h.normWordWeight_pos w a).le
  have hpair_le : ∀ w₁ ∈ wordsWithSum F Rj N₁, ∀ w₂ ∈ wordsWithSum F Rj N₂,
      c_har * (∫ b in S_cut, h.cylWeight Rj Φbar t s w₁ b ∂νbar) *
          (∫ z in S_cut, h.cylWeight Rj Φbar t s w₂ z ∂νbar) ≤
        ∫ z in S_cut, h.cylWeight Rj Φbar t s (w₁ ++ w₂) z ∂νbar :=
      fun w₁ hw₁ w₂ hw₂ ↦ by
    have hF₁ := ((mem_wordsWithSum hRj1).mp hw₁).1
    have hF₂ := ((mem_wordsWithSum hRj1).mp hw₂).1
    have hF₁₂ : ∀ j ∈ w₁ ++ w₂, j ∈ F :=
      fun j hj ↦ (List.mem_append.mp hj).elim (hF₁ j) (hF₂ j)
    set I_w₁ : ℝ := ∫ b in S_cut, h.cylWeight Rj Φbar t s w₁ b ∂νbar
    have hIw₁_nn : 0 ≤ I_w₁ := integral_nonneg fun b ↦ h.cylWeight_nonneg Rj Φbar t s w₁ b
    have hpt_z : ∀ z ∈ S_cut,
        (c_har * I_w₁) * h.cylWeight Rj Φbar t s w₂ z ≤
          h.cylWeight Rj Φbar t s (w₁ ++ w₂) z := fun z hz ↦ by
      have ha : h.wordBranch w₂ z ∈ S_cut := hScut_word w₂ hF₂ z hz
      have hint_b : c_har * I_w₁ ≤ h.cylWeight Rj Φbar t s w₁ (h.wordBranch w₂ z) := by
        have hle_b := setIntegral_mono_on ((hcyl_int w₁ hF₁).const_mul c_har)
          (integrableOn_const (hs := measure_ne_top νbar S_cut)) hScut_m
          fun b hb ↦ hhar_pt w₁ hF₁ (h.wordBranch w₂ z) ha b hb
        rw [integral_const_mul, setIntegral_const, smul_eq_mul] at hle_b
        exact hle_b.trans (mul_le_of_le_one_left
          (h.cylWeight_nonneg Rj Φbar t s w₁ (h.wordBranch w₂ z)) hScut_le1)
      rw [h.cylWeight_append]
      exact mul_le_mul_of_nonneg_right hint_b (h.cylWeight_nonneg Rj Φbar t s w₂ z)
    have hint_z := setIntegral_mono_on ((hcyl_int w₂ hF₂).const_mul (c_har * I_w₁))
      (hcyl_int (w₁ ++ w₂) hF₁₂) hScut_m hpt_z
    rwa [integral_const_mul] at hint_z
  have hlhs : c_har * Z N₁ * Z N₂ =
      ∑ w₁ ∈ wordsWithSum F Rj N₁, ∑ w₂ ∈ wordsWithSum F Rj N₂,
        c_har * (∫ b in S_cut, h.cylWeight Rj Φbar t s w₁ b ∂νbar) *
          (∫ z in S_cut, h.cylWeight Rj Φbar t s w₂ z ∂νbar) := by
    have h1 : c_har * Z N₁ = ∑ w₁ ∈ wordsWithSum F Rj N₁,
        c_har * ∫ b in S_cut, h.cylWeight Rj Φbar t s w₁ b ∂νbar :=
      Finset.mul_sum _ _ c_har
    rw [h1]
    dsimp only [Z]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w₁ _ ↦ by rw [Finset.mul_sum]
  rw [hlhs]
  exact (Finset.sum_le_sum fun w₁ hw₁ ↦ Finset.sum_le_sum fun w₂ hw₂ ↦ hpair_le w₁ hw₁ w₂ hw₂).trans
    (sum_product_append_le_wordsWithSum hRj1 N₁ N₂ fun w ↦
      integral_nonneg fun z ↦ h.cylWeight_nonneg Rj Φbar t s w z)

end IsFullBranchGibbsMarkov

end CylinderHarnack

end Dynamics

end
