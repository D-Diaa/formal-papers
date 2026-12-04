module

public import PaperLib.Combinatorics.SetFamily.SeparatingHash.Basic
public import PaperLib.Computability.ParameterizedComplexity.KernelCrownColorCoding.CrownSunflowerKernel
public import PaperLib.Computability.ParameterizedComplexity.KernelCrownColorCoding.FptKernelization

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPT–Kernelization Equivalence, Crown/Sunflower Kernels, and Alon–Yuster–Zwick Color-Coding

Synthesizes the four foundational pillars of parameterized complexity and kernelization under
standard Lean axioms:

1. **Downey–Fellows–Cygan FPT–kernelization equivalence** (`FptKernelization`).
2. **Erdős–Rado sunflower `d`-Hitting Set kernel and Nemhauser–Trotter `2k` Vertex Cover crown
   kernel** (`CrownSunflowerKernel`).
3. **Alon–Yuster–Zwick color-coding for simple `k`-paths**: equivalence between `HasSimpleKPath`
   and `SimpleGraph.Walk.IsPath`, subset dynamic programming `colorfulPathDP` with
   `2^k * (#V)^2` transition-check bound, random coloring success probability `k! / k^k ≥ e^{-k}`,
   and derandomization via `k`-perfect hash families of size at most
   `e^k * (k * log #V + 1) + 1` (`alonYusterZwick_colorCoding_kPath`).
4. **Unified kernelization and color-coding synthesis**: reducing graph vertex cover to the
   `2`-Hitting Set sunflower kernel `edgeHittingSet`, extracting crowns from nonempty weight-`0`
   Nemhauser–Trotter parts, obstructing `k`-vertex covers via `(2k + 2)`-paths, and combining all
   four pillars in `parameterized_kernel_crown_colorCoding_synthesis`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.HasSimpleKPath`,
  `PaperLib.Computability.SchaeferHolantKernel.HasColorfulPath`,
  `PaperLib.Computability.SchaeferHolantKernel.colorfulPathDP`,
  `PaperLib.Computability.SchaeferHolantKernel.edgeHittingSet`

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.colorfulPathDP_eq_true_iff`,
  `PaperLib.Computability.SchaeferHolantKernel.colorCoding_random_success_prob`,
  `PaperLib.Computability.SchaeferHolantKernel.alonYusterZwick_colorCoding_kPath`,
  `PaperLib.Computability.SchaeferHolantKernel.parameterized_kernel_crown_colorCoding_synthesis`

## References

- N. Alon, R. Yuster, and U. Zwick, *Color-coding*, J. ACM **42** (1995), 844–856,
  doi:10.1145/210332.210337.
- M. Cygan et al., *Parameterized Algorithms*, Springer (2015), Ch. 2 & Ch. 5,
  ISBN 978-3-319-21274-6, doi:10.1007/978-3-319-21275-3.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

/-- A simple graph `G` has a simple `k`-path if there is an injective `v : Fin k → V` with
consecutive vertices adjacent in `G`. -/
def HasSimpleKPath {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ v : Fin k → V, Function.Injective v ∧
    ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)

/-- Definitional unfolding of `HasSimpleKPath`. -/
theorem hasSimpleKPath_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasSimpleKPath G k = (∃ v : Fin k → V, Function.Injective v ∧
      ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) := by rfl

/-- Characterization of `HasSimpleKPath`. -/
@[grind =]
theorem hasSimpleKPath_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasSimpleKPath G k ↔ ∃ v : Fin k → V, Function.Injective v ∧
      ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by rfl

/-- Exact bridge between `HasSimpleKPath G k` (`1 ≤ k`) and `SimpleGraph.Walk.IsPath`. -/
theorem hasSimpleKPath_iff_exists_isPath {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    HasSimpleKPath G k ↔ ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ p.length = k - 1 := by
  constructor
  · rintro ⟨v, hvinj, hvadj⟩
    have hbuild : ∀ (m : ℕ) (w : Fin m → V) (hm : 1 ≤ m),
        (∀ i : ℕ, (hi : i + 1 < m) → G.Adj (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩)) →
        ∃ p : G.Walk (w ⟨0, by omega⟩) (w ⟨m - 1, by omega⟩), p.support = List.ofFn w := by
      intro m; induction m with
      | zero => intro _ hm; omega
      | succ m ih =>
        intro w _ hw; cases m with
        | zero => exact ⟨.nil, by simp [List.ofFn_succ]⟩
        | succ m =>
          rcases ih (fun i ↦ w i.succ) (by omega) (fun i hi ↦ hw (i + 1) (by omega)) with ⟨p, hp⟩
          refine ⟨.cons (hw 0 (by omega)) p, ?_⟩
          rw [SimpleGraph.Walk.support_cons, hp]; conv_rhs => rw [List.ofFn_succ]
          rfl
    rcases hbuild k v hk hvadj with ⟨p, hpsup⟩
    have hplen : p.length = k - 1 := by
      have := p.length_support; rw [hpsup, List.length_ofFn] at this; omega
    exact ⟨_, _, p, by rw [SimpleGraph.Walk.isPath_def, hpsup]; exact List.nodup_ofFn.mpr hvinj,
      hplen⟩
  · rintro ⟨_, _, p, hpath, hplen⟩
    have hsuplen : p.support.length = k := by rw [SimpleGraph.Walk.length_support, hplen]; omega
    refine ⟨fun i ↦ p.getVert i.1, fun i j hij ↦ ?_,
      fun i hi ↦ p.adj_getVert_succ (by omega : i < p.length)⟩
    have h1 : p.support[i.1]'(by omega) = p.support[j.1]'(by omega) := by
      rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
      exact hij
    have heq : (⟨i.1, by omega⟩ : Fin p.support.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hpath.support_nodup h1
    exact Fin.ext (Fin.mk.inj heq)

/-- Predicate asserting that `G` has a colorful path ending at `v` with exact color set `S`. -/
def HasColorfulPath {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (S : Finset (Fin k)) (v : V) : Prop :=
  ∃ (m : ℕ) (_ : m = S.card) (hm1 : 1 ≤ m) (p : Fin m → V), p ⟨m - 1, by omega⟩ = v ∧
    (∀ i : ℕ, (hi : i + 1 < m) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
    Function.Injective (fun i ↦ c (p i)) ∧ Finset.univ.image (fun i ↦ c (p i)) = S

/-- Definitional unfolding of `HasColorfulPath`. -/
theorem hasColorfulPath_def {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (S : Finset (Fin k)) (v : V) :
    HasColorfulPath G c S v = (∃ (m : ℕ) (_ : m = S.card) (hm1 : 1 ≤ m) (p : Fin m → V),
      p ⟨m - 1, by omega⟩ = v ∧
      (∀ i : ℕ, (hi : i + 1 < m) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      Function.Injective (fun i ↦ c (p i)) ∧ Finset.univ.image (fun i ↦ c (p i)) = S) := by rfl

/-- Characterization of `HasColorfulPath`. -/
@[grind =]
theorem hasColorfulPath_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    {S : Finset (Fin k)} {v : V} :
    HasColorfulPath G c S v ↔ ∃ (m : ℕ) (_ : m = S.card) (hm1 : 1 ≤ m) (p : Fin m → V),
      p ⟨m - 1, by omega⟩ = v ∧
      (∀ i : ℕ, (hi : i + 1 < m) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      Function.Injective (fun i ↦ c (p i)) ∧ Finset.univ.image (fun i ↦ c (p i)) = S := by rfl

/-- Explicit subset dynamic programming algorithm deciding `HasColorfulPath G c S v`. -/
def colorfulPathDP {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) (S : Finset (Fin k)) (v : V) : Bool :=
  if S = {c v} then true
  else if _hmem : c v ∈ S then
    decide (∃ u : V, G.Adj u v ∧ colorfulPathDP G c (S.erase (c v)) u = true)
  else false
termination_by S.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem ‹_›

/-- Exact correctness of `colorfulPathDP`. -/
theorem colorfulPathDP_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) (S : Finset (Fin k)) (v : V) :
    colorfulPathDP G c S v = true ↔ HasColorfulPath G c S v := by
  have hmain : ∀ n (S : Finset (Fin k)) (v : V), S.card = n →
      (colorfulPathDP G c S v = true ↔ HasColorfulPath G c S v) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S v hSn; rw [colorfulPathDP]; split_ifs with hsing hmem
      · subst hsing; exact iff_of_true rfl ⟨1, by simp, le_rfl, fun _ ↦ v, rfl,
          fun _ hi ↦ by omega, fun i j _ ↦ Subsingleton.elim i j, by ext x; simp⟩
      · rw [decide_eq_true_eq]
        have hlt : (S.erase (c v)).card < n := hSn ▸ Finset.card_erase_lt_of_mem hmem
        refine ⟨fun ⟨u, huv, hu⟩ ↦ ?_, fun ⟨m, hm, hm1, p, hpv, hpadj, hpinj, hpimg⟩ ↦ ?_⟩
        · rcases (ih _ hlt (S.erase (c v)) u rfl).mp hu with ⟨m, hm, hm1, p, hpv, hpadj, hpinj,
          hpimg⟩
          let q : Fin (m + 1) → V := fun i ↦ if hi : i.1 < m then p ⟨i.1, hi⟩ else v
          have hcv : ∀ j : Fin m, c (p j) ≠ c v := fun j hj ↦
            (Finset.mem_erase.mp (hpimg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).1 hj
          have hcardS : S.card = m + 1 := by have := Finset.card_erase_add_one hmem; omega
          refine ⟨m + 1, hcardS.symm, by omega, q, by simp [q], fun i hi ↦ ?_, fun i j hij ↦ ?_, ?_⟩
          · by_cases him : i + 1 < m
            · simpa [q, show i < m by omega, him] using hpadj i him
            · obtain rfl : i = m - 1 := by omega
              simpa [q, show m - 1 < m by omega, show ¬ (m - 1 + 1 < m) by omega, hpv] using huv
          · by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
            · simp only [q, hi, hj, ↓reduceDIte] at hij; exact Fin.ext (Fin.mk.inj (hpinj hij))
            · simp only [q, hi, hj, ↓reduceDIte] at hij; exact (hcv ⟨i.1, hi⟩ hij).elim
            · simp only [q, hi, hj, ↓reduceDIte] at hij; exact (hcv ⟨j.1, hj⟩ hij.symm).elim
            · exact Fin.ext (by omega)
          · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
            · rw [← hi]; by_cases him : i.1 < m
              · simpa [q, him] using Finset.erase_subset _ _
                  (hpimg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i.1, him⟩ : Fin m)))
              · simpa [q, him] using hmem
            · by_cases hxv : x = c v
              · exact ⟨(⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), by simp [q, hxv]⟩
              · rcases Finset.mem_image.mp (hpimg.symm ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩) with
                  ⟨j, _, rfl⟩
                exact ⟨(⟨j.1, by omega⟩ : Fin (m + 1)), by simp [q, j.2]⟩
        · have hm2 : 2 ≤ m := by
            by_contra h; obtain rfl : m = 1 := by omega
            apply hsing; rw [← hpimg]; ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨i, hi⟩ ↦ by
              rw [← hi, show i = ⟨0, by omega⟩ from Fin.ext (by omega)]; exact congrArg c hpv,
              fun hx ↦ ⟨⟨0, by omega⟩, hx ▸ congrArg c hpv⟩⟩
          let u : V := p ⟨m - 2, by omega⟩
          have huv : G.Adj u v := by
            have h1 := hpadj (m - 2) (by omega)
            rwa [show (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hpv] at h1
          refine ⟨u, huv, (ih _ hlt (S.erase (c v)) u rfl).mpr ?_⟩
          have hcardE : (S.erase (c v)).card = m - 1 := by
            have := Finset.card_erase_add_one hmem; omega
          refine ⟨m - 1, hcardE.symm, by omega, fun i ↦ p ⟨i.1, by omega⟩,
            by simp [u, show m - 1 - 1 = m - 2 by omega], fun i hi ↦ hpadj i (by omega),
            fun _ _ hij ↦ Fin.ext (Fin.mk.inj (hpinj hij)), ?_⟩
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
          refine ⟨fun ⟨i, hi⟩ ↦ ⟨fun heq ↦ ?_,
              hpimg ▸ hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun ⟨hne, hx⟩ ↦ ?_⟩
          · have hval := Fin.mk.inj (hpinj (show c (p ⟨i.1, by omega⟩) = c (p ⟨m - 1, by omega⟩) by
              rw [hpv, ← heq, hi]))
            have := i.2; omega
          · rcases Finset.mem_image.mp (hpimg.symm ▸ hx) with ⟨i, _, rfl⟩
            refine ⟨⟨i.1, by
              by_contra hge
              exact hne (by
                rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega),
                  hpv])⟩, rfl⟩
      · simp only [false_iff]
        rintro ⟨m, _, hm1, p, hpv, _, _, hpimg⟩
        exact hmem (hpimg ▸ Finset.mem_image.mpr
          ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, congrArg c hpv⟩)
  exact hmain S.card S v rfl

/-- Exact table-size and transition-check complexity `2 ^ k * (#V) ^ 2` of `colorfulPathDP`. -/
theorem colorfulPathDP_step_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    (∑ _S : Finset (Fin k), ∑ v : V, (Finset.univ.filter fun u : V ↦ G.Adj u v).card) ≤
      2 ^ k * (Fintype.card V) ^ 2 ∧
    (∑ _S : Finset (Fin k), ∑ _v : V, Fintype.card V) = 2 ^ k * (Fintype.card V) ^ 2 := by
  have heq : (∑ _S : Finset (Fin k), ∑ _v : V, Fintype.card V) = 2 ^ k * (Fintype.card V) ^ 2 := by
    simp [Finset.sum_const, Fintype.card_finset, pow_two]
  exact ⟨heq ▸ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_le_univ _, heq⟩

/-- **Alon–Yuster–Zwick Random Coloring Success Probability**: exact count `k! * k ^ (#V - k)` and
lower bound `e ^ (-k) ≤ k! / k ^ k`. -/
theorem colorCoding_random_success_prob {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (S : Finset V) (hS : S.card = k) :
    let good := (Finset.univ : Finset (V → Fin k)).filter fun c ↦ Set.InjOn c (S : Set V)
    good.card = k.factorial * k ^ (Fintype.card V - k) ∧
    (1 ≤ k →
      (good.card : ℝ) / (Fintype.card (V → Fin k) : ℝ) = (k.factorial : ℝ) / (k : ℝ) ^ k ∧
      Real.exp (-(k : ℝ)) ≤ (good.card : ℝ) / (Fintype.card (V → Fin k) : ℝ)) := by
  classical
  intro good
  let e : {c : V → Fin k // Set.InjOn c (S : Set V)} ≃ (S ↪ Fin k) × ({v : V // v ∉ S} → Fin k) :=
    ⟨fun ⟨c, hc⟩ ↦ (⟨fun x ↦ c x.1, fun _ _ h ↦ Subtype.ext (hc (by simp) (by simp) h)⟩,
        fun x ↦ c x.1),
     fun ⟨f, g⟩ ↦ ⟨fun v ↦ if hv : v ∈ S then f ⟨v, hv⟩ else g ⟨v, hv⟩, fun x hx y hy hxy ↦ by
       simp only [Finset.mem_coe] at hx hy; simp only [hx, hy, ↓reduceDIte] at hxy
       exact Subtype.mk.inj (f.injective hxy)⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (funext fun v ↦ by dsimp only; split_ifs <;> rfl),
     fun ⟨_, _⟩ ↦ Prod.ext (Function.Embedding.ext fun _ ↦ by simp)
       (funext fun x ↦ by simp [x.2])⟩
  have hcomp_card : Fintype.card {v : V // v ∉ S} = Fintype.card V - k := by
    rw [show Fintype.card {v : V // v ∉ S} = (Finset.univ \ S).card by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS]
  have hgood_card : good.card = k.factorial * k ^ (Fintype.card V - k) := by
    rw [show good.card = Fintype.card {c : V → Fin k // Set.InjOn c (S : Set V)} by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, hS, Nat.descFactorial_self, hcomp_card]
  refine ⟨hgood_card, fun hk ↦ ?_⟩
  have htot : Fintype.card (V → Fin k) = k ^ k * k ^ (Fintype.card V - k) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_add,
      Nat.add_sub_of_le (hS ▸ Finset.card_le_univ S)]
  have hprob : (good.card : ℝ) / (Fintype.card (V → Fin k) : ℝ) =
      (k.factorial : ℝ) / (k : ℝ) ^ k := by
    rw [hgood_card, htot]; push_cast
    rw [mul_div_mul_right _ _ (ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) ^ (Fintype.card V - k)))]
  refine ⟨hprob, ?_⟩; rw [hprob, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by positivity)), inv_div]
  exact Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k

/-- Derandomization bridge to `PaperLib.HashFamily.IsPerfectHashFamily` and `colorfulPathDP`. -/
theorem isPerfectHashFamily_of_coloringFamily {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (H : Finset (V → Fin k))
    (hphf : ∀ S : Finset V, S.card = k → ∃ c ∈ H, Set.InjOn c (S : Set V)) :
    (Set.InjOn (fun (v : V) (c : H) ↦ c.1 v) ((Finset.univ : Finset V) : Set V) →
      PaperLib.HashFamily.IsPerfectHashFamily
        (Finset.univ.image fun (v : V) (c : H) ↦ c.1 v) k) ∧
    (HasSimpleKPath G k ↔ ∃ c ∈ H, ∃ v : V, colorfulPathDP G c Finset.univ v = true) := by
  classical
  refine ⟨fun hinj ↦ (PaperLib.HashFamily.isPerfectHashFamily_image_iff hinj k).mpr
      fun S _ hSc ↦ by
    rcases hphf S hSc with ⟨c, hcH, hcinj⟩; exact ⟨⟨c, hcH⟩, hcinj⟩,
    ⟨fun ⟨p, hpinj, hpadj⟩ ↦ ?_, fun ⟨c, _, v, hdp⟩ ↦ ?_⟩⟩
  · rcases hphf (Finset.univ.image p)
      (by rw [Finset.card_image_of_injective _ hpinj]; simp) with ⟨c, hcH, hcinj⟩
    have hcpinj : Function.Injective (fun i : Fin k ↦ c (p i)) := fun i j hij ↦
      hpinj (hcinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hij)
    exact ⟨c, hcH, p ⟨k - 1, by omega⟩, (colorfulPathDP_eq_true_iff G c Finset.univ _).mpr
      ⟨k, by simp, hk, p, rfl, hpadj, hcpinj,
        Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hcpinj]; simp)⟩⟩
  · rcases (colorfulPathDP_eq_true_iff G c Finset.univ v).mp hdp with
      ⟨m, hm, _, p, _, hpadj, hpinj, _⟩
    obtain rfl : m = k := by simpa using hm
    exact ⟨p, fun _ _ hij ↦ hpinj (congrArg c hij), hpadj⟩

/-- **Alon–Yuster–Zwick Derandomized Color-Coding Theorem for Simple `k`-Paths**. -/
theorem alonYusterZwick_colorCoding_kPath {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : Finset (V → Fin k),
      (H.card : ℝ) ≤ Real.exp (k : ℝ) * ((k : ℝ) * Real.log (Fintype.card V : ℝ) + 1) + 1 ∧
      (∀ S : Finset V, S.card = k → ∃ c ∈ H, Set.InjOn c (S : Set V)) ∧
      (HasSimpleKPath G k ↔ ∃ c ∈ H, ∃ v : V, colorfulPathDP G c Finset.univ v = true) := by
  classical
  set n := Fintype.card V
  by_cases hkn : k ≤ n
  · have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans hk hkn)
    let B : ℝ := Real.exp (k : ℝ) * ((k : ℝ) * Real.log (n : ℝ) + 1)
    let t : ℕ := Nat.floor B + 1
    have ht_gt : B < (t : ℝ) := by push_cast [t]; exact Nat.lt_floor_add_one B
    have ht_le : (t : ℝ) ≤ B + 1 := by
      have : (Nat.floor B : ℝ) ≤ B := Nat.floor_le (by positivity); push_cast [t]; linarith
    let ℬ : Finset (Finset V) := Finset.univ.powersetCard k
    let p : ℝ := (k.factorial : ℝ) / (k : ℝ) ^ k
    have hp_ge : Real.exp (-(k : ℝ)) ≤ p := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
        (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by positivity)), inv_div]
      exact Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
    have htot_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    let badFor : Finset V → Finset (Fin t → (V → Fin k)) := fun S ↦
      Finset.univ.filter fun f ↦ ∀ i : Fin t, ¬ Set.InjOn (f i) (S : Set V)
    have hbad_card : ∀ S ∈ ℬ, ((badFor S).card : ℝ) ≤
        ((1 - p) * (Fintype.card (V → Fin k) : ℝ)) ^ t := fun S hS ↦ by
      let miss := (Finset.univ : Finset (V → Fin k)).filter fun c ↦ ¬ Set.InjOn c (S : Set V)
      have hmiss : (miss.card : ℝ) = (1 - p) * (Fintype.card (V → Fin k) : ℝ) := by
        let good := (Finset.univ : Finset (V → Fin k)).filter fun c ↦ Set.InjOn c (S : Set V)
        have hsum : (good.card : ℝ) + (miss.card : ℝ) = (Fintype.card (V → Fin k) : ℝ) := by
          exact_mod_cast (show good.card + miss.card = Fintype.card (V → Fin k) by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
              show good ∪ miss = Finset.univ by ext c; simp [good, miss, em], Finset.card_univ])
        have hgp := ((colorCoding_random_success_prob S (Finset.mem_powersetCard.mp hS).2).2 hk).1
        have : (good.card : ℝ) = p * (Fintype.card (V → Fin k) : ℝ) := by
          dsimp only [p]; rw [← hgp, div_mul_cancel₀ _ (ne_of_gt htot_pos)]
        linarith
      rw [show (badFor S).card = miss.card ^ t by
        rw [show (badFor S).card = Fintype.card (Fin t → miss) by
          rw [← Fintype.card_coe]; exact Fintype.card_congr
            ⟨fun x i ↦
              ⟨x.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2 i⟩⟩,
             fun g ↦ ⟨fun i ↦ (g i).1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp (g i).2).2⟩⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]]
      push_cast; rw [hmiss]
    let badAll := ℬ.biUnion badFor
    have hbadAll_lt : (badAll.card : ℝ) < (Fintype.card (Fin t → (V → Fin k)) : ℝ) := by
      have h1 : (badAll.card : ℝ) ≤
          (ℬ.card : ℝ) * ((1 - p) * (Fintype.card (V → Fin k) : ℝ)) ^ t :=
        (by exact_mod_cast Finset.card_biUnion_le : (badAll.card : ℝ) ≤ _).trans
          ((Finset.sum_le_sum hbad_card).trans (by simp))
      have hℬ_le : (ℬ.card : ℝ) ≤ (n : ℝ) ^ k := by
        exact_mod_cast (show ℬ.card ≤ n ^ k by
          rw [Finset.card_powersetCard, Finset.card_univ]; exact Nat.choose_le_pow n k)
      have h1mp_nn : 0 ≤ 1 - p := by
        have hle : k.factorial ≤ k ^ k := by
          have h1 := (colorCoding_random_success_prob (Finset.univ : Finset (Fin k))
            (by simp : (Finset.univ : Finset (Fin k)).card = k)).1
          have h2 : ((Finset.univ : Finset (Fin k → Fin k)).filter
              fun c ↦ Set.InjOn c ((Finset.univ : Finset (Fin k)) : Set (Fin k))).card ≤
              Fintype.card (Fin k → Fin k) := Finset.card_le_univ _
          rw [h1] at h2; simpa using h2
        have hp1 : p ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) ^ k)).mpr (by exact_mod_cast hle)
        linarith
      have h1mp_exp : (1 - p) ^ t ≤ Real.exp (-(p * (t : ℝ))) := by
        calc (1 - p) ^ t ≤ (Real.exp (-p)) ^ t :=
              pow_le_pow_left₀ h1mp_nn (by linarith [Real.add_one_le_exp (-p)]) t
          _ = Real.exp ((t : ℝ) * (-p)) := (Real.exp_nat_mul (-p) t).symm
          _ = Real.exp (-(p * (t : ℝ))) := by ring_nf
      have hexp_lt : (n : ℝ) ^ k * Real.exp (-(p * (t : ℝ))) < 1 := by
        rw [show (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) by
          rw [Real.exp_nat_mul, Real.exp_log hnR_pos], ← Real.exp_add, Real.exp_lt_one_iff]
        have hpt : (k : ℝ) * Real.log (n : ℝ) + 1 < p * (t : ℝ) := by
          calc (k : ℝ) * Real.log (n : ℝ) + 1 = Real.exp (-(k : ℝ)) * B := by
                dsimp only [B]
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ < Real.exp (-(k : ℝ)) * (t : ℝ) := mul_lt_mul_of_pos_left ht_gt (Real.exp_pos _)
            _ ≤ p * (t : ℝ) := mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg t)
        linarith
      rw [show (Fintype.card (Fin t → (V → Fin k)) : ℝ) = (Fintype.card (V → Fin k) : ℝ) ^ t by
        simp]
      calc (badAll.card : ℝ) ≤
            ((ℬ.card : ℝ) * (1 - p) ^ t) * (Fintype.card (V → Fin k) : ℝ) ^ t := by
            rw [mul_pow] at h1; linarith
        _ ≤ ((n : ℝ) ^ k * Real.exp (-(p * (t : ℝ)))) * (Fintype.card (V → Fin k) : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hℬ_le h1mp_exp (pow_nonneg h1mp_nn t) (by positivity))
              (pow_nonneg (le_of_lt htot_pos) t)
        _ < 1 * (Fintype.card (V → Fin k) : ℝ) ^ t :=
            mul_lt_mul_of_pos_right hexp_lt (pow_pos htot_pos t)
        _ = (Fintype.card (V → Fin k) : ℝ) ^ t := one_mul _
    rcases Finset.exists_mem_notMem_of_card_lt_card
      (show badAll.card < (Finset.univ : Finset (Fin t → (V → Fin k))).card by
        rw [Finset.card_univ]; exact_mod_cast hbadAll_lt) with ⟨f, _, hfnot⟩
    have hHsep : ∀ S : Finset V, S.card = k → ∃ c ∈ Finset.univ.image f, Set.InjOn c (S : Set V) :=
      fun S hSc ↦ by
        have hfnotS : f ∉ badFor S := fun h ↦ hfnot (Finset.mem_biUnion.mpr
          ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩, h⟩)
        simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and,
          not_forall, not_not] at hfnotS
        rcases hfnotS with ⟨i, hi⟩; exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hi⟩
    exact ⟨Finset.univ.image f,
      (Nat.cast_le.mpr ((Finset.card_image_le).trans (by simp))).trans ht_le,
      hHsep, (isPerfectHashFamily_of_coloringFamily G hk _ hHsep).2⟩
  · refine ⟨∅, ?_, fun S hSc ↦ absurd (hSc ▸ Finset.card_le_univ S) hkn, ?_⟩
    · have hlog : 0 ≤ Real.log (n : ℝ) := by
        cases n with
        | zero => simp
        | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
      simpa using (by positivity :
        (0 : ℝ) ≤ Real.exp (k : ℝ) * ((k : ℝ) * Real.log (n : ℝ) + 1) + 1)
    · simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
      rintro ⟨p, hpinj, _⟩; exact hkn (by simpa using Fintype.card_le_of_injective p hpinj)

/-- Concrete witness for Alon–Yuster–Zwick color-coding on `SimpleGraph.pathGraph 4`. -/
private theorem pathGraph_colorCoding_witness :
    HasSimpleKPath (SimpleGraph.pathGraph 4) 4 ∧
    colorfulPathDP (SimpleGraph.pathGraph 4) id Finset.univ (3 : Fin 4) = true ∧
    ¬ HasSimpleKPath (SimpleGraph.pathGraph 4) 5 := by
  refine ⟨⟨id, Function.injective_id, fun _ _ ↦ by simp [SimpleGraph.pathGraph_adj]⟩,
    (colorfulPathDP_eq_true_iff (SimpleGraph.pathGraph 4) id Finset.univ (3 : Fin 4)).mpr
      ⟨4, by simp, by decide, id, rfl, fun _ _ ↦ by simp [SimpleGraph.pathGraph_adj],
        Function.injective_id, by simp⟩,
    fun ⟨p, hpinj, _⟩ ↦ by have := Fintype.card_le_of_injective p hpinj; simp at this⟩

/-! ## Unified FPT, Kernelization, Crown, and Color-Coding Synthesis -/

section ParameterizedSynthesis

/-- Canonical `2`-Hitting Set instance on the edge pairs `{u, v}` of a finite graph `G`. -/
def edgeHittingSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : DHittingSetInstance V where
  sets := (Finset.univ.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ G.Adj u v
  d := 2
  k := k
  card_le := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2.le

/-- Definitional unfolding of `edgeHittingSet`. -/
theorem edgeHittingSet_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    edgeHittingSet G k =
      ⟨(Finset.univ.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ G.Adj u v,
        2, k, fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2.le⟩ := by
  rfl

/-- Arity field of `edgeHittingSet G k`. -/
@[simp, grind =]
theorem edgeHittingSet_d {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : (edgeHittingSet G k).d = 2 := by rfl

/-- Budget field of `edgeHittingSet G k`. -/
@[simp, grind =]
theorem edgeHittingSet_k {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : (edgeHittingSet G k).k = k := by rfl

/-- Existence of a `k`-hitting set for `edgeHittingSet G k` coincides with existence of a
`k`-vertex cover in `G`. -/
theorem edgeHittingSet_hasHittingSet_iff_vertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    HasHittingSet (edgeHittingSet G k) ↔
      ∃ C : Finset V, C.card ≤ k ∧ G.IsVertexCover (C : Set V) := by
  rw [hasHittingSet_iff]
  constructor
  · rintro ⟨H, hHk, hhit⟩
    refine ⟨H, hHk, fun {u v} huv ↦ ?_⟩
    have hne : u ≠ v := G.ne_of_adj huv
    have hmem : ({u, v} : Finset V) ∈ (edgeHittingSet G k).sets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
        u, Finset.mem_insert_self _ _, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hne, huv⟩
    rcases hhit {u, v} hmem with ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwH, hwuv⟩
    rcases Finset.mem_insert.mp hwuv with rfl | hwv
    · exact Or.inl (Finset.mem_coe.mpr hwH)
    · rw [Finset.mem_singleton.mp hwv] at hwH; exact Or.inr (Finset.mem_coe.mpr hwH)
  · rintro ⟨C, hCk, hC⟩
    refine ⟨C, hCk, fun e he ↦ ?_⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, v, hv, _, huv⟩
    rcases hC huv with huC | hvC
    · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp huC, hu⟩⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hvC, hv⟩⟩

/-- Whenever the weight-`0` part `D.V₀` of a Nemhauser–Trotter decomposition is nonempty,
`(D.V₀, D.V₁)` forms a valid crown in `G`. -/
theorem nemhauserTrotter_crown_of_nonempty {V : Type*} {G : SimpleGraph V}
    (D : NemhauserTrotterDecomp G) (hne : D.V₀.Nonempty) : IsCrown G D.V₀ D.V₁ :=
  isCrown_iff.mpr ⟨hne, D.disj_01, D.V₀_indep, D.neighbors_V₀_sub_V₁, D.matching_V₁_V₀⟩

/-- A simple `(2 * k + 2)`-path in `G` forces `k + 1` vertex-disjoint edges, obstructing any
vertex cover of size at most `k`. -/
theorem not_vertexCover_of_hasSimpleKPath {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hpath : HasSimpleKPath G (2 * k + 2)) :
    ¬ ∃ C : Finset V, C.card ≤ k ∧ G.IsVertexCover (C : Set V) := by
  classical
  rcases hasSimpleKPath_iff.mp hpath with ⟨v, hvinj, hvadj⟩
  rintro ⟨C, hCk, hC⟩
  have hedge : ∀ i : Fin (k + 1),
      ∃ u ∈ C, u = v ⟨2 * i.1, by omega⟩ ∨ u = v ⟨2 * i.1 + 1, by omega⟩ := fun i ↦ by
    rcases hC (hvadj (2 * i.1) (by omega)) with h1 | h2
    · exact ⟨_, Finset.mem_coe.mp h1, Or.inl rfl⟩
    · exact ⟨_, Finset.mem_coe.mp h2, Or.inr rfl⟩
  choose f hfC hfeq using hedge
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hijval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
    rcases hfeq i with hi | hi <;> rcases hfeq j with hj | hj <;>
      have hidx := Fin.mk.inj (hvinj (hi.symm.trans (hij.trans hj))) <;> omega
  have hcard : k + 1 ≤ C.card := by
    calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
      _ = ((Finset.univ : Finset (Fin (k + 1))).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ C.card := Finset.card_le_card fun _ hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfC i
  omega

/-- Combined theorem uniting the FPT–kernelization equivalence, the Erdős–Rado sunflower kernel on
`edgeHittingSet G k`, the Nemhauser–Trotter `2k` crown kernel on `G`, and Alon–Yuster–Zwick
color-coding `(2 * k + 2)`-path obstruction. -/
theorem parameterized_kernel_crown_colorCoding_synthesis {αΓ : Type} [Finite αΓ]
    (κ : List αΓ → ℕ) (L : Set (List αΓ)) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (IsFixedParameterTractable (id : List αΓ → List αΓ) κ L ↔
      IsDecidableLanguage (id : List αΓ → List αΓ) L ∧
      ∃ K : List αΓ → List αΓ, IsKernelization (id : List αΓ → List αΓ) κ L K) ∧
    (∃ D : NemhauserTrotterDecomp G,
      (D.V₀.Nonempty → IsCrown G D.V₀ D.V₁) ∧
      (HasHittingSet (dHittingSetSunflowerKernel (edgeHittingSet G k)) ↔
        D.V₁.card ≤ k ∧ ∃ S : Finset {v : V // v ∈ D.Vhalf},
          S.card ≤ k - D.V₁.card ∧ (G.induce (D.Vhalf : Set V)).IsVertexCover (S : Set _)) ∧
      (dHittingSetSunflowerKernel (edgeHittingSet G k)).sets.card ≤ 2 * (k + 1) ^ 2 ∧
      (HasHittingSet (dHittingSetSunflowerKernel (edgeHittingSet G k)) →
        D.Vhalf.card ≤ 2 * (k - D.V₁.card) ∧ D.Vhalf.card ≤ 2 * k)) ∧
    (∃ H : Finset (V → Fin (2 * k + 2)),
      (H.card : ℝ) ≤
        Real.exp ((2 * k + 2 : ℕ) : ℝ) *
          (((2 * k + 2 : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ) + 1) + 1 ∧
      (HasSimpleKPath G (2 * k + 2) ↔
        ∃ c ∈ H, ∃ v : V, colorfulPathDP G c Finset.univ v = true) ∧
      ((∃ c ∈ H, ∃ v : V, colorfulPathDP G c Finset.univ v = true) →
        ¬ HasHittingSet (dHittingSetSunflowerKernel (edgeHittingSet G k)))) := by
  refine ⟨fpt_iff_decidable_existsKernelization κ L, ?_, ?_⟩
  · rcases nemhauserTrotter_crownVertexCover_twoK G with ⟨D, hvc, h2k⟩
    rcases sunflower_hittingSet_kernel (edgeHittingSet G k) with ⟨_, _, hsf, hsz, _⟩
    have hiff : HasHittingSet (dHittingSetSunflowerKernel (edgeHittingSet G k)) ↔
        D.V₁.card ≤ k ∧ ∃ S : Finset {v : V // v ∈ D.Vhalf},
          S.card ≤ k - D.V₁.card ∧ (G.induce (D.Vhalf : Set V)).IsVertexCover (S : Set _) :=
      hsf.trans ((edgeHittingSet_hasHittingSet_iff_vertexCover G k).trans (hvc k))
    refine ⟨D, nemhauserTrotter_crown_of_nonempty D, hiff, ?_, fun hhit ↦ ?_⟩
    · simpa [edgeHittingSet_d, edgeHittingSet_k, Nat.factorial_two, mul_comm] using hsz
    · exact h2k k ((edgeHittingSet_hasHittingSet_iff_vertexCover G k).mp (hsf.mp hhit))
  · rcases alonYusterZwick_colorCoding_kPath G (by omega : 1 ≤ 2 * k + 2) with
      ⟨H, hHcard, _, hHdp⟩
    refine ⟨H, hHcard, hHdp, fun hdp ↦ ?_⟩
    rcases sunflower_hittingSet_kernel (edgeHittingSet G k) with ⟨_, _, hsf, _, _⟩
    intro hhit
    exact not_vertexCover_of_hasSimpleKPath (hHdp.mpr hdp)
      ((edgeHittingSet_hasHittingSet_iff_vertexCover G k).mp (hsf.mp hhit))

/-- Non-vacuity synthesis witness on `SimpleGraph.pathGraph 5` and nonempty binary strings:
a `4`-path detected by `colorfulPathDP` refutes any `1`-hitting set of the sunflower kernel of
`edgeHittingSet (pathGraph 5) 1`, while for `k = 2` both the sunflower kernel and a
Nemhauser–Trotter decomposition with `D.Vhalf.card ≤ 4` witness a `2`-vertex cover, alongside an
explicit FPT kernelization equivalence instance. -/
private theorem parameterized_kernel_crown_colorCoding_path5_witness :
    IsFixedParameterTractable (id : List Bool → List Bool) List.length {w : List Bool | w ≠ []} ∧
    (∃ K : List Bool → List Bool,
      IsKernelization (id : List Bool → List Bool) List.length {w : List Bool | w ≠ []} K) ∧
    (HasSimpleKPath (SimpleGraph.pathGraph 5) 4 ∧
      ¬ HasHittingSet (dHittingSetSunflowerKernel (edgeHittingSet (SimpleGraph.pathGraph 5) 1))) ∧
    (HasHittingSet (dHittingSetSunflowerKernel (edgeHittingSet (SimpleGraph.pathGraph 5) 2)) ∧
      ∃ D : NemhauserTrotterDecomp (SimpleGraph.pathGraph 5), D.Vhalf.card ≤ 4) := by
  have hdecP : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun w : List Bool ↦ !(w.isEmpty)) :=
    (((computableInPolyTime_const id unaryUnit 0).prodMk
      (computableInPolyTime_length id)).comp
        computableInPolyTime_lt_unary).of_eq fun w ↦ by cases w <;> rfl
  have hFPT : IsFixedParameterTractable (id : List Bool → List Bool) List.length
      {w : List Bool | w ≠ []} :=
    isFixedParameterTractable_iff.mpr <|
      inFPT_iff.mpr ⟨fun w ↦ !w.isEmpty, fun w ↦ by cases w <;> simp,
        hdecP.computableInFPTTime⟩
  rcases (fpt_iff_decidable_existsKernelization List.length {w : List Bool | w ≠ []}).mp hFPT
    with ⟨_, hKer⟩
  have h4path : HasSimpleKPath (SimpleGraph.pathGraph 5) 4 :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
      fun _ _ ↦ by simp [SimpleGraph.pathGraph_adj]⟩
  have hno1 : ¬ HasHittingSet
      (dHittingSetSunflowerKernel (edgeHittingSet (SimpleGraph.pathGraph 5) 1)) := by
    rcases sunflower_hittingSet_kernel (edgeHittingSet (SimpleGraph.pathGraph 5) 1) with
      ⟨_, _, hsf, _, _⟩
    intro hhit
    exact not_vertexCover_of_hasSimpleKPath (k := 1) h4path
      ((edgeHittingSet_hasHittingSet_iff_vertexCover _ 1).mp (hsf.mp hhit))
  have hvc2 : ∃ C : Finset (Fin 5), C.card ≤ 2 ∧
      (SimpleGraph.pathGraph 5).IsVertexCover (C : Set _) :=
    ⟨{1, 3}, by decide, fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]⟩
  rcases sunflower_hittingSet_kernel (edgeHittingSet (SimpleGraph.pathGraph 5) 2) with
    ⟨_, _, hsf2, _, _⟩
  have hhit2 : HasHittingSet
      (dHittingSetSunflowerKernel (edgeHittingSet (SimpleGraph.pathGraph 5) 2)) :=
    hsf2.mpr ((edgeHittingSet_hasHittingSet_iff_vertexCover _ 2).mpr hvc2)
  rcases nemhauserTrotter_crownVertexCover_twoK (SimpleGraph.pathGraph 5) with ⟨D, _, h2k⟩
  exact ⟨hFPT, hKer, ⟨h4path, hno1⟩, ⟨hhit2, D, (h2k 2 hvc2).2⟩⟩

end ParameterizedSynthesis

end PaperLib.Computability.SchaeferHolantKernel
