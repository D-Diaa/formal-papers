module

public import PaperLib.Dynamics.Topological.ChainPoset.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Dynamics.Topological.ChainPoset.CantorObstruction
import PaperLib.Dynamics.Topological.ChainPoset.CompleteLyapunov
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Noncompact Chain Recurrence, Properness, Interval Posets, and Compact-Locus Obstructions

This module develops noncompact and order-theoretic aspects of discrete-time chain recurrence
and chain-component posets under standard Lean axioms:

1. **Topological chain-component poset**: `PaperLib.Dynamics.topChainRecurrentSet`,
   `PaperLib.Dynamics.topChainSetoid`, `PaperLib.Dynamics.TopChainComponent`, coincidence with
   `chainRecurrentSet` on compact pseudometric spaces, and
   `PaperLib.Dynamics.topChainComponentOrderIsoOfConj`.
2. **Closedness and compactness**: `PaperLib.Dynamics.isClosed_chainLe_of_continuous`,
   `PaperLib.Dynamics.isClosed_chainComponent_set_of_continuous`, and
   `PaperLib.Dynamics.isCompact_chainComponent_set_of_isCompact`.
3. **Homeomorphism chain reversal**: `PaperLib.Dynamics.chainLe_symm_iff_of_compactSpace`,
   `PaperLib.Dynamics.mem_chainRecurrentSet_symm_iff_of_compactSpace`, and
   `PaperLib.Dynamics.chainComponentOrderDualIsoSymm`.
4. **Public chain-reachability sets**: `PaperLib.Dynamics.chainReachSet`,
   `PaperLib.Dynamics.isOpen_chainReachSet`,
   `PaperLib.Dynamics.image_closure_chainReachSet_subset_of_continuous`, and
   `PaperLib.Dynamics.isClopen_subtype_chainReachSet_inter_chainRecurrentSet`.
5. **Monotone maps on closed intervals**:
   `PaperLib.Dynamics.chainRecurrentSet_eq_fixedPoints_of_monotone`,
   `PaperLib.Dynamics.chainLe_of_le_of_continuous_monotone_le_id`,
   `PaperLib.Dynamics.not_chainLe_of_monotone_exists_lt`,
   `PaperLib.Dynamics.fixedPointsOrderIsoChainComponent`,
   `PaperLib.Dynamics.chainComponent_eq_subsingleton_of_eq_id`, and
   `PaperLib.Dynamics.chainComponent_id_Icc`.
6. **Hurley noncompact invariance lemmas**:
   `PaperLib.Dynamics.image_chainRecurrentSet_subset_of_continuous`,
   `PaperLib.Dynamics.image_chainRecurrentSet_eq_of_isProperMap`,
   `PaperLib.Dynamics.chainRecurrentSet_iterate_eq_of_uniformContinuous`, and
   `PaperLib.Dynamics.image_chainRecurrentSet_eq_of_locallyCompact_isCompact`.
7. **Compact-locus Cantor obstruction**:
   `PaperLib.Dynamics.not_denselyOrdered_chainComponentOn_of_isCompact` and
   `PaperLib.Dynamics.not_denselyOrdered_chainComponent_of_isCompact_chainRecurrentSet`.
8. **Benchmarks and sharpness witnesses**:
   `PaperLib.Dynamics.noncompactLyapunov_witness_id_real`,
   `PaperLib.Dynamics.noncompactLyapunov_witness_unitInterval_sq`, and
   `PaperLib.Dynamics.noncompactLyapunov_witness_noncompact_not_surjective`.

## Main declarations

- `PaperLib.Dynamics.topChainRecurrentSet`, `PaperLib.Dynamics.topChainSetoid`,
  `PaperLib.Dynamics.TopChainComponent`, `PaperLib.Dynamics.topChainComponentOrderIsoOfConj`.
- `PaperLib.Dynamics.isClosed_chainLe_of_continuous`,
  `PaperLib.Dynamics.isClosed_chainComponent_set_of_continuous`,
  `PaperLib.Dynamics.isCompact_chainComponent_set_of_isCompact`.
- `PaperLib.Dynamics.chainLe_symm_iff_of_compactSpace`,
  `PaperLib.Dynamics.chainComponentOrderDualIsoSymm`.
- `PaperLib.Dynamics.chainReachSet`, `PaperLib.Dynamics.isOpen_chainReachSet`,
  `PaperLib.Dynamics.image_closure_chainReachSet_subset_of_continuous`,
  `PaperLib.Dynamics.isClopen_subtype_chainReachSet_inter_chainRecurrentSet`.
- `PaperLib.Dynamics.chainRecurrentSet_eq_fixedPoints_of_monotone`,
  `PaperLib.Dynamics.chainLe_of_le_of_continuous_monotone_le_id`,
  `PaperLib.Dynamics.not_chainLe_of_monotone_exists_lt`,
  `PaperLib.Dynamics.fixedPointsOrderIsoChainComponent`,
  `PaperLib.Dynamics.chainComponent_eq_subsingleton_of_eq_id`,
  `PaperLib.Dynamics.chainComponent_id_Icc`.
- `PaperLib.Dynamics.image_chainRecurrentSet_subset_of_continuous`,
  `PaperLib.Dynamics.image_chainRecurrentSet_eq_of_isProperMap`,
  `PaperLib.Dynamics.chainRecurrentSet_iterate_eq_of_uniformContinuous`,
  `PaperLib.Dynamics.image_chainRecurrentSet_eq_of_locallyCompact_isCompact`.
- `PaperLib.Dynamics.not_denselyOrdered_chainComponentOn_of_isCompact`,
  `PaperLib.Dynamics.not_denselyOrdered_chainComponent_of_isCompact_chainRecurrentSet`.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped BigOperators
open Dynamics

namespace PaperLib.Dynamics

universe u v

/-! ### Topological chain-component poset -/

section TopChainComponent

variable {X : Type u} [TopologicalSpace X]

/-- The topological open-cover chain-recurrent set `{x : X | TopChainLe f x x}` of a self-map
`f : X → X` on an arbitrary topological space. -/
@[expose]
def topChainRecurrentSet (f : X → X) : Set X := {x : X | TopChainLe f x x}

/-- Definitional expansion of `PaperLib.Dynamics.topChainRecurrentSet`. -/
lemma topChainRecurrentSet_def (f : X → X) :
    topChainRecurrentSet f = {x : X | TopChainLe f x x} := rfl

/-- Membership characterization of `PaperLib.Dynamics.topChainRecurrentSet`. -/
@[simp, grind =]
lemma mem_topChainRecurrentSet_iff {f : X → X} {x : X} :
    x ∈ topChainRecurrentSet f ↔ TopChainLe f x x := Iff.rfl

/-- On a compact pseudometric space, `topChainRecurrentSet f` coincides with
`chainRecurrentSet f`. -/
theorem topChainRecurrentSet_eq_chainRecurrentSet_of_compactSpace {X : Type u}
    [PseudoMetricSpace X] [CompactSpace X] (f : X → X) :
    topChainRecurrentSet f = chainRecurrentSet f := by
  ext x; rw [mem_topChainRecurrentSet_iff, mem_chainRecurrentSet_iff_chainLe,
    topChainLe_iff_chainLe_of_compactSpace]

/-- Conjugacy invariance of `topChainRecurrentSet` between arbitrary topological spaces. -/
theorem mem_topChainRecurrentSet_iff_of_conj {Y : Type v} [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x : X) :
    x ∈ topChainRecurrentSet f ↔ h x ∈ topChainRecurrentSet g :=
  topChainLe_iff_of_conj h hconj x x

/-- Equivalence relation on `topChainRecurrentSet f` identifying mutually
`TopChainLe`-reachable points. -/
@[expose]
def topChainSetoid (f : X → X) : Setoid (topChainRecurrentSet f) where
  r x y := TopChainLe f x.1 y.1 ∧ TopChainLe f y.1 x.1
  iseqv :=
    { refl := fun x ↦ ⟨x.2, x.2⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨TopChainLe.trans h₁.1 h₂.1, TopChainLe.trans h₂.2 h₁.2⟩ }

/-- Characterization of the relation in `PaperLib.Dynamics.topChainSetoid`. -/
@[simp, grind =]
lemma topChainSetoid_r (f : X → X) (x y : topChainRecurrentSet f) :
    (topChainSetoid f).r x y ↔ TopChainLe f x.1 y.1 ∧ TopChainLe f y.1 x.1 := Iff.rfl

/-- Poset of topological chain components of `f : X → X`, ordered in the Lyapunov-decreasing
direction `[x] ≤ [y] ↔ TopChainLe f y.1 x.1`. -/
abbrev TopChainComponent (f : X → X) : Type _ := Quotient (topChainSetoid f)

instance instPartialOrderTopChainComponent (f : X → X) :
    PartialOrder (TopChainComponent f) where
  le := Quotient.lift₂ (fun x y ↦ TopChainLe f y.1 x.1) fun _ _ _ _ hx hy ↦
    propext ⟨fun h ↦ TopChainLe.trans hy.2 (TopChainLe.trans h hx.1),
      fun h ↦ TopChainLe.trans hy.1 (TopChainLe.trans h hx.2)⟩
  le_refl := fun a ↦ Quotient.inductionOn a fun x ↦ x.2
  le_trans := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ hab hbc ↦
    TopChainLe.trans hbc hab
  le_antisymm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ hab hba ↦ Quotient.sound ⟨hba, hab⟩

namespace TopChainComponent

/-- Order characterization on `TopChainComponent f`: `[x] ≤ [y] ↔ TopChainLe f y.1 x.1`. -/
@[simp, grind =]
theorem mk_le_mk_iff {f : X → X} {x y : topChainRecurrentSet f} :
    Quotient.mk (topChainSetoid f) x ≤ Quotient.mk (topChainSetoid f) y ↔
      TopChainLe f y.1 x.1 := Iff.rfl

/-- Strict order characterization on `TopChainComponent f`. -/
@[simp, grind =]
theorem mk_lt_mk_iff {f : X → X} {x y : topChainRecurrentSet f} :
    Quotient.mk (topChainSetoid f) x < Quotient.mk (topChainSetoid f) y ↔
      TopChainLe f y.1 x.1 ∧ ¬ TopChainLe f x.1 y.1 := lt_iff_le_not_ge

/-- Equality characterization on `TopChainComponent f`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f : X → X} {x y : topChainRecurrentSet f} :
    Quotient.mk (topChainSetoid f) x = Quotient.mk (topChainSetoid f) y ↔
      TopChainLe f x.1 y.1 ∧ TopChainLe f y.1 x.1 := Quotient.eq

end TopChainComponent

/-- Order isomorphism `TopChainComponent f ≃o TopChainComponent g` induced by a topological
conjugacy `h : X ≃ₜ Y` between arbitrary topological spaces. -/
@[expose]
def topChainComponentOrderIsoOfConj {Y : Type v} [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) :
    TopChainComponent f ≃o TopChainComponent g where
  toFun := Quotient.map
    (fun x ↦ ⟨h x.1, (mem_topChainRecurrentSet_iff_of_conj h hconj x.1).mp x.2⟩)
    fun _ _ hxy ↦ ⟨TopChainLe.map_of_conj h hconj hxy.1, TopChainLe.map_of_conj h hconj hxy.2⟩
  invFun := Quotient.map
    (fun y ↦ ⟨h.symm y.1, (mem_topChainRecurrentSet_iff_of_conj h hconj (h.symm y.1)).mpr
      (by rw [Homeomorph.apply_symm_apply]; exact y.2)⟩)
    fun x y hxy ↦
      ⟨(topChainLe_iff_of_conj h hconj (h.symm x.1) (h.symm y.1)).mpr
          (by rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact hxy.1),
        (topChainLe_iff_of_conj h hconj (h.symm y.1) (h.symm x.1)).mpr
          (by rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact hxy.2)⟩
  left_inv := fun a ↦ Quotient.inductionOn a fun x ↦ by
    change Quotient.mk (topChainSetoid f) ⟨h.symm (h x.1), _⟩ =
      Quotient.mk (topChainSetoid f) x
    congr 1; exact Subtype.ext (h.symm_apply_apply x.1)
  right_inv := fun b ↦ Quotient.inductionOn b fun y ↦ by
    change Quotient.mk (topChainSetoid g) ⟨h (h.symm y.1), _⟩ =
      Quotient.mk (topChainSetoid g) y
    congr 1; exact Subtype.ext (h.apply_symm_apply y.1)
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun x y ↦ by
    change TopChainLe g (h y.1) (h x.1) ↔ TopChainLe f y.1 x.1
    exact (topChainLe_iff_of_conj h hconj y.1 x.1).symm

/-- Action of `topChainComponentOrderIsoOfConj` on quotient classes. -/
@[simp]
theorem topChainComponentOrderIsoOfConj_mk {Y : Type v} [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g)
    (x : topChainRecurrentSet f) :
    topChainComponentOrderIsoOfConj h hconj (Quotient.mk (topChainSetoid f) x) =
      Quotient.mk (topChainSetoid g)
        ⟨h x.1, (mem_topChainRecurrentSet_iff_of_conj h hconj x.1).mp x.2⟩ := rfl

/-- Action of `(topChainComponentOrderIsoOfConj h hconj).symm` on quotient classes. -/
@[simp]
theorem topChainComponentOrderIsoOfConj_symm_mk {Y : Type v} [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g)
    (y : topChainRecurrentSet g) :
    (topChainComponentOrderIsoOfConj h hconj).symm (Quotient.mk (topChainSetoid g) y) =
      Quotient.mk (topChainSetoid f)
        ⟨h.symm y.1, (mem_topChainRecurrentSet_iff_of_conj h hconj (h.symm y.1)).mpr
          (by rw [Homeomorph.apply_symm_apply]; exact y.2)⟩ := rfl

end TopChainComponent

/-! ### Chain-endpoint helpers, closedness, and homeomorphism reversal -/

section ChainHelpersAndClosedness

variable {X : Type*} [PseudoMetricSpace X]

private lemma epsChain_trans {f : X → X} {ε : ℝ} {x y z : X}
    (hxy : ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε)
    (hyz : ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = y ∧ s (Fin.last n) = z ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = z ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε := by
  rcases hxy with ⟨n₁, hn₁, s₁, h10, h1n, h1step⟩; rcases hyz with ⟨n₂, hn₂, s₂, h20, h2n, h2step⟩
  let s : Fin (n₁ + n₂ + 1) → X := fun j ↦
    if h : j.1 ≤ n₁ then s₁ ⟨j.1, by omega⟩ else s₂ ⟨j.1 - n₁, by omega⟩
  refine ⟨n₁ + n₂, by omega, s, by simp [s, h10], ?_, fun i ↦ ?_⟩
  · have hnot : ¬ (n₁ + n₂ ≤ n₁) := by omega
    simp only [s, Fin.val_last, hnot, ↓reduceDIte]
    exact (congrArg s₂ (Fin.ext (by simp) :
      (⟨n₁ + n₂ - n₁, by omega⟩ : Fin (n₂ + 1)) = Fin.last n₂)).trans h2n
  · by_cases hi_lt : i.1 < n₁
    · have hc : i.castSucc.1 ≤ n₁ := by simp only [Fin.val_castSucc]; omega
      have hs : i.succ.1 ≤ n₁ := by simp only [Fin.val_succ]; omega
      simp only [s, hc, hs, ↓reduceDIte]; exact h1step ⟨i.1, hi_lt⟩
    · by_cases hi_eq : i.1 = n₁
      · have hc : i.castSucc.1 ≤ n₁ := by simp only [Fin.val_castSucc, hi_eq, le_refl]
        have hs : ¬ i.succ.1 ≤ n₁ := by simp only [Fin.val_succ, hi_eq]; omega
        simp only [s, hc, hs, ↓reduceDIte]
        have h1 : (⟨i.castSucc.1, by omega⟩ : Fin (n₁ + 1)) = Fin.last n₁ :=
          Fin.ext (by simp [hi_eq])
        have h2 : (⟨i.succ.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = (⟨0, hn₂⟩ : Fin n₂).succ :=
          Fin.ext (by simp [hi_eq])
        rw [h1, h1n, ← h20, h2]; exact h2step ⟨0, hn₂⟩
      · have hc : ¬ i.castSucc.1 ≤ n₁ := by simp only [Fin.val_castSucc]; omega
        have hs : ¬ i.succ.1 ≤ n₁ := by simp only [Fin.val_succ]; omega
        simp only [s, hc, hs, ↓reduceDIte]
        let k : Fin n₂ := ⟨i.1 - n₁, by omega⟩
        have h1 : (⟨i.castSucc.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = k.castSucc :=
          Fin.ext (by simp [k])
        have h2 : (⟨i.succ.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = k.succ :=
          Fin.ext (by simp only [Fin.val_succ, k]; omega)
        rw [h1, h2]; exact h2step k

private lemma epsChain_replace_end {f : X → X} {δ η ε : ℝ} (hδε : δ ≤ ε) (hsum : δ + η ≤ ε)
    {a b b' : X}
    (hchain : ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = a ∧ s (Fin.last n) = b ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < δ)
    (hb : dist b b' < η) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = a ∧ s (Fin.last n) = b' ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε := by
  rcases hchain with ⟨n, hn, s, hs0, hsn, hsstep⟩
  let s' : Fin (n + 1) → X := fun j ↦ if j = Fin.last n then b' else s j
  have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
  refine ⟨n, hn, s', by simp [s', h0ne, hs0], by simp [s'], fun i ↦ ?_⟩
  have hcast : i.castSucc ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
  rw [show s' i.castSucc = s i.castSucc by simp [s', hcast]]
  by_cases hlast : i.succ = Fin.last n
  · rw [show s' i.succ = b' by simp [s', hlast]]
    have hstep := hsstep i; rw [hlast, hsn] at hstep
    exact (dist_triangle (f (s i.castSucc)) b b').trans_lt ((add_lt_add hstep hb).trans_le hsum)
  · rw [show s' i.succ = s i.succ by simp [s', hlast]]; exact (hsstep i).trans_le hδε

private lemma epsChain_replace_start {f : X → X} {δ η ε : ℝ} (hδε : δ ≤ ε) (hsum : η + δ ≤ ε)
    {a a' b : X} (ha : dist (f a') (f a) < η)
    (hchain : ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = a ∧ s (Fin.last n) = b ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < δ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = a' ∧ s (Fin.last n) = b ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε := by
  rcases hchain with ⟨n, hn, s, hs0, hsn, hsstep⟩
  let s' : Fin (n + 1) → X := fun j ↦ if j = 0 then a' else s j
  have h0ne : Fin.last n ≠ (0 : Fin (n + 1)) := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
  refine ⟨n, hn, s', by simp [s'], by simp [s', h0ne, hsn], fun i ↦ ?_⟩
  rw [show s' i.succ = s i.succ by simp [s', Fin.succ_ne_zero i]]
  by_cases hi0 : i.castSucc = 0
  · rw [show s' i.castSucc = a' by simp [s', hi0]]
    have hstep := hsstep i; rw [hi0, hs0] at hstep
    exact (dist_triangle (f a') (f a) (s i.succ)).trans_lt ((add_lt_add ha hstep).trans_le hsum)
  · rw [show s' i.castSucc = s i.castSucc by simp [s', hi0]]; exact (hsstep i).trans_le hδε

/-- For a continuous map `f : X → X` on a pseudometric space, the metric chain relation
`{p : X × X | ChainLe f p.1 p.2}` is closed in `X × X`. -/
theorem isClosed_chainLe_of_continuous {f : X → X} (hf : Continuous f) :
    IsClosed {p : X × X | ChainLe f p.1 p.2} := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, y⟩ hxy ε hε
  obtain ⟨δ, hδ_pos, hδ_mod⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε / 3) (by positivity)
  obtain ⟨⟨x', y'⟩, hp', hdist_p⟩ :=
    Metric.mem_closure_iff.mp hxy (min δ (ε / 3)) (lt_min hδ_pos (by positivity))
  simp only [Prod.dist_eq, max_lt_iff, lt_min_iff] at hdist_p
  have hfx : dist (f x) (f x') < ε / 3 := by
    rw [dist_comm]; exact hδ_mod (by rw [dist_comm]; exact hdist_p.1.1)
  exact epsChain_replace_end (δ := 2 * ε / 3) (η := ε / 3) (by linarith) (by linarith)
    (epsChain_replace_start (δ := ε / 3) (η := ε / 3) (by linarith) (by linarith) hfx
      (hp' (ε / 3) (by positivity))) (by rw [dist_comm]; exact hdist_p.2.2)

/-- For a continuous map `f : X → X`, every chain component in `chainRecurrentSet f` is closed
in `X`. -/
theorem isClosed_chainComponent_set_of_continuous {f : X → X} (hf : Continuous f)
    (x₀ : chainRecurrentSet f) :
    IsClosed {y : X | y ∈ chainRecurrentSet f ∧ ChainLe f x₀.1 y ∧ ChainLe f y x₀.1} := by
  have heq : {y : X | y ∈ chainRecurrentSet f ∧ ChainLe f x₀.1 y ∧ ChainLe f y x₀.1} =
      chainRecurrentSet f ∩ ({y : X | ChainLe f x₀.1 y} ∩ {y : X | ChainLe f y x₀.1}) := by
    ext y; simp
  exact heq ▸ (isClosed_chainRecurrentSet hf).inter ((ChainLe.isClosed_setOf f x₀.1).inter
    ((isClosed_chainLe_of_continuous hf).preimage (continuous_id.prodMk continuous_const)))

/-- If `f : X → X` is continuous and `chainRecurrentSet f` is compact, then every chain component
is compact in `X`. -/
theorem isCompact_chainComponent_set_of_isCompact {f : X → X} (hf : Continuous f)
    (hCR : IsCompact (chainRecurrentSet f)) (x₀ : chainRecurrentSet f) :
    IsCompact {y : X | y ∈ chainRecurrentSet f ∧ ChainLe f x₀.1 y ∧ ChainLe f y x₀.1} :=
  hCR.of_isClosed_subset (isClosed_chainComponent_set_of_continuous hf x₀) fun _ hy ↦ hy.1

private lemma chainLe_symm_of_compactSpace {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (h : Y ≃ₜ Y) {x y : Y} (hyx : ChainLe h y x) : ChainLe h.symm x y := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_mod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.symm.continuous) ε hε
  obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := hyx δ hδ_pos
  let t : Fin (n + 1) → Y := fun j ↦ s ⟨n - j.1, by omega⟩
  have ht0 : t 0 = x := (congrArg s (Fin.ext (by simp) :
    (⟨n - (0 : Fin (n + 1)).1, by omega⟩ : Fin (n + 1)) = Fin.last n)).trans hsn
  have htn : t (Fin.last n) = y := (congrArg s (Fin.ext (by simp) :
    (⟨n - (Fin.last n).1, by omega⟩ : Fin (n + 1)) = 0)).trans hs0
  refine ⟨n, hn, t, ht0, htn, fun k ↦ ?_⟩
  let i : Fin n := ⟨n - 1 - k.1, by omega⟩
  have hcast : t k.castSucc = s i.succ := by
    dsimp [t]; congr 1; ext; simp only [Fin.val_succ, i]; omega
  have hsucc : t k.succ = s i.castSucc := by
    dsimp [t]; congr 1; ext; simp only [Fin.val_castSucc, i]; omega
  rw [hcast, hsucc]; simpa only [Homeomorph.symm_apply_apply, dist_comm] using hδ_mod (hsstep i)

/-- On a compact pseudometric space, chain reachability for the inverse homeomorphism `h.symm`
reverses the direction of `ChainLe h`. -/
theorem chainLe_symm_iff_of_compactSpace {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (h : Y ≃ₜ Y) (x y : Y) : ChainLe h.symm x y ↔ ChainLe h y x :=
  ⟨fun hxy ↦ by simpa only [Homeomorph.symm_symm] using chainLe_symm_of_compactSpace h.symm hxy,
    chainLe_symm_of_compactSpace h⟩

/-- On a compact pseudometric space, a homeomorphism and its inverse share the exact same
chain-recurrent set. -/
theorem mem_chainRecurrentSet_symm_iff_of_compactSpace {Y : Type*} [PseudoMetricSpace Y]
    [CompactSpace Y] (h : Y ≃ₜ Y) (x : Y) :
    x ∈ chainRecurrentSet h.symm ↔ x ∈ chainRecurrentSet h := by
  rw [mem_chainRecurrentSet_iff_chainLe, mem_chainRecurrentSet_iff_chainLe]
  exact chainLe_symm_iff_of_compactSpace h x x

/-- On a compact pseudometric space, a homeomorphism `h : X ≃ₜ X` induces an order isomorphism
`ChainComponent h.symm ≃o (ChainComponent h)ᵒᵈ`. -/
@[expose]
def chainComponentOrderDualIsoSymm {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (h : Y ≃ₜ Y) : ChainComponent h.symm ≃o (ChainComponent h)ᵒᵈ :=
  let toF : ChainComponent h.symm → (ChainComponent h)ᵒᵈ := Quotient.lift
    (fun x : chainRecurrentSet h.symm ↦ OrderDual.toDual (Quotient.mk (chainSetoid h)
      ⟨x.1, (mem_chainRecurrentSet_symm_iff_of_compactSpace h x.1).mp x.2⟩))
    fun x y hxy ↦ by
      rw [EmbeddingLike.apply_eq_iff_eq, ChainComponent.mk_eq_mk_iff]
      exact ⟨(chainLe_symm_iff_of_compactSpace h y.1 x.1).mp hxy.2,
        (chainLe_symm_iff_of_compactSpace h x.1 y.1).mp hxy.1⟩
  let invF : (ChainComponent h)ᵒᵈ → ChainComponent h.symm := fun a ↦ Quotient.lift
    (fun x : chainRecurrentSet h ↦ Quotient.mk (chainSetoid h.symm)
      ⟨x.1, (mem_chainRecurrentSet_symm_iff_of_compactSpace h x.1).mpr x.2⟩)
    (fun x y hxy ↦ by
      rw [ChainComponent.mk_eq_mk_iff]
      exact ⟨(chainLe_symm_iff_of_compactSpace h x.1 y.1).mpr hxy.2,
        (chainLe_symm_iff_of_compactSpace h y.1 x.1).mpr hxy.1⟩)
    (OrderDual.ofDual a)
  { toFun := toF
    invFun := invF
    left_inv := fun a ↦ Quotient.inductionOn a fun _ ↦ rfl
    right_inv := fun a ↦ (show ∀ b : ChainComponent h,
        toF (invF (OrderDual.toDual b)) = OrderDual.toDual b from
      fun b ↦ Quotient.inductionOn b fun _ ↦ rfl) (OrderDual.ofDual a)
    map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun x y ↦ by
      change OrderDual.toDual (Quotient.mk (chainSetoid h) _) ≤
          OrderDual.toDual (Quotient.mk (chainSetoid h) _) ↔
        Quotient.mk (chainSetoid h.symm) x ≤ Quotient.mk (chainSetoid h.symm) y
      rw [OrderDual.toDual_le_toDual, ChainComponent.mk_le_mk_iff,
        ChainComponent.mk_le_mk_iff, chainLe_symm_iff_of_compactSpace h y.1 x.1] }

/-- Action of `chainComponentOrderDualIsoSymm` on quotient classes. -/
@[simp]
theorem chainComponentOrderDualIsoSymm_mk {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (h : Y ≃ₜ Y) (x : chainRecurrentSet h.symm) :
    chainComponentOrderDualIsoSymm h (Quotient.mk (chainSetoid h.symm) x) =
      OrderDual.toDual (Quotient.mk (chainSetoid h)
        ⟨x.1, (mem_chainRecurrentSet_symm_iff_of_compactSpace h x.1).mp x.2⟩) := rfl

/-- Action of `(chainComponentOrderDualIsoSymm h).symm` on order-dual quotient classes. -/
@[simp]
theorem chainComponentOrderDualIsoSymm_symm_mk {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (h : Y ≃ₜ Y) (x : chainRecurrentSet h) :
    (chainComponentOrderDualIsoSymm h).symm
        (OrderDual.toDual (Quotient.mk (chainSetoid h) x)) =
      Quotient.mk (chainSetoid h.symm)
        ⟨x.1, (mem_chainRecurrentSet_symm_iff_of_compactSpace h x.1).mpr x.2⟩ := rfl

end ChainHelpersAndClosedness

/-! ### Public chain-reachability sets and clopen traps -/

section ChainReachSet

variable {X : Type*} [PseudoMetricSpace X]

/-- The `ε`-chain-reachable set from `x` under `f`: all points `y` reachable from `x` by a
finite `ε`-chain of length at least `1`. -/
@[expose]
def chainReachSet (f : X → X) (x : X) (ε : ℝ) : Set X :=
  {y : X | ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
    s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε}

/-- Definitional expansion of `PaperLib.Dynamics.chainReachSet`. -/
lemma chainReachSet_def (f : X → X) (x : X) (ε : ℝ) :
    chainReachSet f x ε = {y : X | ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε} := rfl

/-- Membership characterization of `PaperLib.Dynamics.chainReachSet`. -/
@[grind =]
lemma mem_chainReachSet_iff {f : X → X} {x y : X} {ε : ℝ} :
    y ∈ chainReachSet f x ε ↔ ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε :=
  Iff.rfl

/-- For any self-map `f : X → X` and `ε : ℝ`, `chainReachSet f x ε` is open in `X`. -/
theorem isOpen_chainReachSet (f : X → X) (x : X) (ε : ℝ) :
    IsOpen (chainReachSet f x ε) := by
  rw [Metric.isOpen_iff]; intro y hy
  obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := mem_chainReachSet_iff.mp hy
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hlast_succ : lastIdx.succ = Fin.last n := Fin.ext (by simp [lastIdx]; omega)
  let r : ℝ := ε - dist (f (s lastIdx.castSucc)) y
  have hr : 0 < r := by have := hsstep lastIdx; rw [hlast_succ, hsn] at this; linarith
  refine ⟨r, hr, fun y' hy' ↦ mem_chainReachSet_iff.mpr ?_⟩
  let s' : Fin (n + 1) → X := fun j ↦ if j = Fin.last n then y' else s j
  have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
  refine ⟨n, hn, s', by simp [s', h0ne, hs0], by simp [s'], fun i ↦ ?_⟩
  have hcast : i.castSucc ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
  rw [show s' i.castSucc = s i.castSucc by simp [s', hcast]]
  by_cases hsucc : i.succ = Fin.last n
  · rw [show s' i.succ = y' by simp [s', hsucc]]
    have hi_eq : i = lastIdx := Fin.ext (by
      have := congrArg Fin.val hsucc; simp only [Fin.val_succ, Fin.val_last] at this
      simp [lastIdx]; omega)
    subst hi_eq; rw [Metric.mem_ball, dist_comm] at hy'
    linarith [dist_triangle (f (s lastIdx.castSucc)) y y']
  · rw [show s' i.succ = s i.succ by simp [s', hsucc]]; exact hsstep i

/-- For a continuous map `f : X → X` and `0 < ε`, the closure of `chainReachSet f x ε` maps
into `chainReachSet f x ε` under `f`. -/
theorem image_closure_chainReachSet_subset_of_continuous {f : X → X} (hf : Continuous f)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    f '' closure (chainReachSet f x ε) ⊆ chainReachSet f x ε := by
  rintro _ ⟨z, hz_cl, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_mod⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) ε hε
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz_cl δ hδ_pos
  have hf_dist : dist (f w) (f z) < ε := hδ_mod (by simpa only [dist_comm] using hwz)
  refine mem_chainReachSet_iff.mpr (epsChain_trans (mem_chainReachSet_iff.mp hw)
    ⟨1, le_rfl, fun j ↦ if j.1 = 0 then w else f z, rfl, rfl, fun i ↦ ?_⟩)
  have hc : (if i.castSucc.1 = 0 then w else f z) = w := by simp
  have hs : (if i.succ.1 = 0 then w else f z) = f z := by simp
  dsimp only; rwa [hc, hs]

/-- If `f` is continuous and `J ⊆ chainRecurrentSet f`, then the restriction of
`chainReachSet f x ε` to `J` is clopen in `J`. -/
theorem isClopen_subtype_chainReachSet_inter_chainRecurrentSet {f : X → X} (hf : Continuous f)
    {J : Set X} (hJ : J ⊆ chainRecurrentSet f) (x : X) (ε : ℝ) :
    IsClopen ((Subtype.val : J → X) ⁻¹' chainReachSet f x ε) := by
  refine ⟨?_, (isOpen_chainReachSet f x ε).preimage continuous_subtype_val⟩
  rw [← closure_subset_iff_isClosed]; intro y hy_cl
  rcases le_or_gt ε 0 with hε_nonpos | hε_pos
  · have hempty : chainReachSet f x ε = ∅ := by
      ext z; simp only [mem_chainReachSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, hn, s, _, _, hsstep⟩
      linarith [hsstep ⟨0, hn⟩, dist_nonneg (x := f (s (⟨0, hn⟩ : Fin n).castSucc))
        (y := s (⟨0, hn⟩ : Fin n).succ)]
    rw [hempty, Set.preimage_empty, closure_empty] at hy_cl
    exact False.elim (Set.notMem_empty y hy_cl)
  · have hy_clX : y.1 ∈ closure (chainReachSet f x ε) :=
      Continuous.closure_preimage_subset continuous_subtype_val (chainReachSet f x ε) hy_cl
    have hfy_reach : f y.1 ∈ chainReachSet f x ε :=
      image_closure_chainReachSet_subset_of_continuous hf x hε_pos ⟨y.1, hy_clX, rfl⟩
    obtain ⟨hfy_y, _⟩ := ChainLe.map_self_of_continuous hf (hJ y.2)
    exact mem_chainReachSet_iff.mpr
      (epsChain_trans (mem_chainReachSet_iff.mp hfy_reach) (hfy_y ε hε_pos))

end ChainReachSet

/-! ### Monotone self-maps on closed intervals -/

section MonotoneIntervalMaps

private lemma monotone_chain_lt_of_lt_map {a b : ℝ} {f : Set.Icc a b → Set.Icc a b}
    (hf : Monotone f) (z : Set.Icc a b) {n : ℕ} (s : Fin (n + 1) → Set.Icc a b) (hs0 : s 0 < z)
    (hsstep : ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < z.1 - (f z).1) :
    ∀ j : Fin (n + 1), s j < z := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact hs0
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt_succ hk
    have hsk := ih (Nat.lt_trans hk_lt (Nat.lt_succ_self n))
    have hstep := hsstep ⟨k, hk_lt⟩
    change |(f (s ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self n)⟩)).1 - (s ⟨k + 1, hk⟩).1| <
      z.1 - (f z).1 at hstep
    exact Subtype.coe_lt_coe.mp (by
      linarith [(abs_lt.mp hstep).1, Subtype.coe_le_coe.mpr (hf hsk.le)])

private lemma monotone_chain_gt_of_map_gt {a b : ℝ} {f : Set.Icc a b → Set.Icc a b}
    (hf : Monotone f) (z : Set.Icc a b) {n : ℕ} (s : Fin (n + 1) → Set.Icc a b) (hs0 : z < s 0)
    (hsstep : ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < (f z).1 - z.1) :
    ∀ j : Fin (n + 1), z < s j := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact hs0
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt_succ hk
    have hsk := ih (Nat.lt_trans hk_lt (Nat.lt_succ_self n))
    have hstep := hsstep ⟨k, hk_lt⟩
    change |(f (s ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self n)⟩)).1 - (s ⟨k + 1, hk⟩).1| <
      (f z).1 - z.1 at hstep
    exact Subtype.coe_lt_coe.mp (by
      linarith [(abs_lt.mp hstep).2, Subtype.coe_le_coe.mpr (hf hsk.le)])

/-- For any (possibly discontinuous) monotone self-map `f` on `Set.Icc a b`, the chain-recurrent
set equals the fixed-point set `Function.fixedPoints f`. -/
theorem chainRecurrentSet_eq_fixedPoints_of_monotone {a b : ℝ}
    {f : Set.Icc a b → Set.Icc a b} (hf : Monotone f) :
    chainRecurrentSet f = Function.fixedPoints f := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · by_contra hz_fix; change f z ≠ z at hz_fix
    rcases lt_or_gt_of_ne hz_fix with hz_lt | hz_gt
    · obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ :=
        (mem_chainRecurrentSet_iff_chainLe f z).mp hz _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hz_lt))
      let t : Fin ((n - 1) + 1) → Set.Icc a b := fun j ↦ s ⟨j.1 + 1, by omega⟩
      have ht0_dist : dist (f z) (t 0) < z.1 - (f z).1 := by
        have h0 := hsstep ⟨0, hn⟩; have hc : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
        have hs : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
        rwa [hc, hs, hs0] at h0
      change |(f z).1 - (t 0).1| < z.1 - (f z).1 at ht0_dist
      have hlast := monotone_chain_lt_of_lt_map hf z t
        (Subtype.coe_lt_coe.mp (by linarith [(abs_lt.mp ht0_dist).1]))
        (fun i ↦ by
          let k : Fin n := ⟨i.1 + 1, by omega⟩
          have h1 : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (n + 1)) = k.castSucc :=
            Fin.ext (by simp [k, Fin.val_castSucc])
          have h2 : (⟨i.succ.1 + 1, by omega⟩ : Fin (n + 1)) = k.succ :=
            Fin.ext (by simp [k, Fin.val_succ])
          simpa only [t, h1, h2] using hsstep k) (Fin.last (n - 1))
      have hidx : (⟨(Fin.last (n - 1)).1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp; omega)
      have hlast_eq : t (Fin.last (n - 1)) = s (Fin.last n) := congrArg s hidx
      rw [hlast_eq, hsn] at hlast; exact lt_irrefl z hlast
    · obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ :=
        (mem_chainRecurrentSet_iff_chainLe f z).mp hz _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hz_gt))
      let t : Fin ((n - 1) + 1) → Set.Icc a b := fun j ↦ s ⟨j.1 + 1, by omega⟩
      have ht0_dist : dist (f z) (t 0) < (f z).1 - z.1 := by
        have h0 := hsstep ⟨0, hn⟩; have hc : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
        have hs : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
        rwa [hc, hs, hs0] at h0
      change |(f z).1 - (t 0).1| < (f z).1 - z.1 at ht0_dist
      have hlast := monotone_chain_gt_of_map_gt hf z t
        (Subtype.coe_lt_coe.mp (by linarith [(abs_lt.mp ht0_dist).2]))
        (fun i ↦ by
          let k : Fin n := ⟨i.1 + 1, by omega⟩
          have h1 : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (n + 1)) = k.castSucc :=
            Fin.ext (by simp [k, Fin.val_castSucc])
          have h2 : (⟨i.succ.1 + 1, by omega⟩ : Fin (n + 1)) = k.succ :=
            Fin.ext (by simp [k, Fin.val_succ])
          simpa only [t, h1, h2] using hsstep k) (Fin.last (n - 1))
      have hidx : (⟨(Fin.last (n - 1)).1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp; omega)
      have hlast_eq : t (Fin.last (n - 1)) = s (Fin.last n) := congrArg s hidx
      rw [hlast_eq, hsn] at hlast; exact lt_irrefl z hlast
  · rw [mem_chainRecurrentSet_iff_chainLe]; change f z = z at hz
    simpa only [hz] using chainLe_self_map f z

/-- If `f : Set.Icc a b → Set.Icc a b` is continuous, monotone, and satisfies `∀ z, f z ≤ z`,
then between fixed points `x ≤ y` one always has downward chain reachability `ChainLe f y x`. -/
theorem chainLe_of_le_of_continuous_monotone_le_id {a b : ℝ}
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf_le : ∀ z, f z ≤ z) {x y : Set.Icc a b} (hx : f x = x) (hy : f y = y)
    (hxy : x ≤ y) : ChainLe f y x := by
  intro ε hε
  let S : Set ℝ :=
    {t : ℝ | t ∈ Set.Icc x.1 y.1 ∧ ∃ u : Set.Icc a b, u.1 = t ∧ u ∈ chainReachSet f y ε}
  have hy_reach : y ∈ chainReachSet f y ε := by
    have hfy : f y ∈ chainReachSet f y ε := mem_chainReachSet_iff.mpr
      ⟨1, le_rfl, fun j ↦ if j.1 = 0 then y else f y, rfl, rfl, fun i ↦ by
        have hc : (if i.castSucc.1 = 0 then y else f y) = y := by simp
        have hs : (if i.succ.1 = 0 then y else f y) = f y := by simp
        dsimp only; rw [hc, hs, dist_self]; exact hε⟩
    rwa [hy] at hfy
  have hS_ne : S.Nonempty := ⟨y.1, ⟨hxy, le_rfl⟩, y, rfl, hy_reach⟩
  have hS_bdd : BddBelow S := ⟨x.1, fun _ ht ↦ ht.1.1⟩
  let w₀ : ℝ := sInf S
  have hw₀_ge : x.1 ≤ w₀ := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have hw₀_le : w₀ ≤ y.1 := csInf_le hS_bdd ⟨⟨hxy, le_rfl⟩, y, rfl, hy_reach⟩
  let u₀ : Set.Icc a b := ⟨w₀, x.2.1.trans hw₀_ge, hw₀_le.trans y.2.2⟩
  have hu₀_cl : u₀ ∈ closure (chainReachSet f y ε) := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    obtain ⟨_, ⟨_, u, rfl, hu_reach⟩, htw⟩ :=
      Metric.mem_closure_iff.mp (csInf_mem_closure hS_ne hS_bdd) δ hδ
    exact ⟨u, hu_reach, htw⟩
  have hfu₀_reach : f u₀ ∈ chainReachSet f y ε :=
    image_closure_chainReachSet_subset_of_continuous hf_cont y hε ⟨u₀, hu₀_cl, rfl⟩
  have hxu₀ : x ≤ u₀ := Subtype.coe_le_coe.mp hw₀_ge
  have hu₀y : u₀ ≤ y := Subtype.coe_le_coe.mp hw₀_le
  have hfu₀_memS : (f u₀).1 ∈ S :=
    ⟨⟨hx ▸ hf_mono hxu₀, (hf_le u₀).trans hu₀y⟩, f u₀, rfl, hfu₀_reach⟩
  have hfu₀_eq : f u₀ = u₀ :=
    le_antisymm (hf_le u₀) (Subtype.coe_le_coe.mp (csInf_le hS_bdd hfu₀_memS))
  have hu₀_reach : u₀ ∈ chainReachSet f y ε := hfu₀_eq ▸ hfu₀_reach
  have hx_eq_u₀ : x = u₀ := by
    by_contra hne; have hlt : x < u₀ := lt_of_le_of_ne hxu₀ hne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_chainReachSet f y ε) u₀ hu₀_reach
    let t : ℝ := max x.1 (u₀.1 - r / 2)
    have hxt : x.1 ≤ t := le_max_left _ _
    have htu₀ : t < u₀.1 := max_lt (Subtype.coe_lt_coe.mp hlt) (by linarith)
    let v : Set.Icc a b := ⟨t, x.2.1.trans hxt, (htu₀.le.trans hu₀y).trans y.2.2⟩
    have hv_ball : v ∈ Metric.ball u₀ r := by
      rw [Metric.mem_ball]; change |t - u₀.1| < r
      rw [abs_of_neg (sub_neg.mpr htu₀), neg_sub]; linarith [le_max_right x.1 (u₀.1 - r / 2)]
    exact htu₀.not_ge (csInf_le hS_bdd ⟨⟨hxt, htu₀.le.trans hw₀_le⟩, v, rfl, hr_sub hv_ball⟩)
  exact mem_chainReachSet_iff.mp (hx_eq_u₀ ▸ hu₀_reach)

/-- If `f : Set.Icc a b → Set.Icc a b` is monotone and admits some `z ∈ Set.Ioo x y` with
`f z < z`, then `x` cannot chain-reach `y`. -/
theorem not_chainLe_of_monotone_exists_lt {a b : ℝ} {f : Set.Icc a b → Set.Icc a b}
    (hf_mono : Monotone f) {x y : Set.Icc a b}
    (hgap : ∃ z ∈ Set.Ioo x y, f z < z) : ¬ ChainLe f x y := by
  obtain ⟨z, ⟨hxz, hzy⟩, hfz⟩ := hgap; intro hchain
  obtain ⟨n, _, s, hs0, hsn, hsstep⟩ := hchain _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hfz))
  have hlast := monotone_chain_lt_of_lt_map hf_mono z s (hs0.symm ▸ hxz) hsstep (Fin.last n)
  rw [hsn] at hlast; exact (hlast.trans hzy).false

/-- Order isomorphism `Function.fixedPoints f ≃o ChainComponent f` for a continuous monotone map
`f : Set.Icc a b → Set.Icc a b` satisfying `∀ z, f z ≤ z` and `f z < z` somewhere inside every
nontrivial interval between distinct fixed points. -/
@[expose]
noncomputable def fixedPointsOrderIsoChainComponent {a b : ℝ}
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf_le : ∀ z, f z ≤ z)
    (hgap : ∀ u v : Function.fixedPoints f, u < v → ∃ z ∈ Set.Ioo u.1 v.1, f z < z) :
    Function.fixedPoints f ≃o ChainComponent f := by
  have hCR_eq : chainRecurrentSet f = Function.fixedPoints f :=
    chainRecurrentSet_eq_fixedPoints_of_monotone hf_mono
  have hle_iff : ∀ u v : Function.fixedPoints f, u ≤ v ↔ ChainLe f v.1 u.1 := fun u v ↦
    ⟨chainLe_of_le_of_continuous_monotone_le_id hf_cont hf_mono hf_le u.2 v.2, fun hvu ↦ by
      by_contra hnot; have hlt : v < u := lt_of_not_ge hnot
      exact not_chainLe_of_monotone_exists_lt hf_mono (hgap v u hlt) hvu⟩
  have heq_of_setoid : ∀ x y : chainRecurrentSet f, (chainSetoid f).r x y → x.1 = y.1 :=
    fun x y hxy ↦ congrArg Subtype.val (le_antisymm
      ((hle_iff ⟨x.1, hCR_eq ▸ x.2⟩ ⟨y.1, hCR_eq ▸ y.2⟩).mpr hxy.2)
      ((hle_iff ⟨y.1, hCR_eq ▸ y.2⟩ ⟨x.1, hCR_eq ▸ x.2⟩).mpr hxy.1))
  exact
    { toFun := fun u ↦ Quotient.mk (chainSetoid f) ⟨u.1, hCR_eq.symm ▸ u.2⟩
      invFun := Quotient.lift (fun x : chainRecurrentSet f ↦ ⟨x.1, hCR_eq ▸ x.2⟩)
        fun _ _ hxy ↦ Subtype.ext (heq_of_setoid _ _ hxy)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by change ChainLe f v.1 u.1 ↔ u ≤ v; exact (hle_iff u v).symm }

/-- Application of `PaperLib.Dynamics.fixedPointsOrderIsoChainComponent` on a fixed point. -/
@[simp]
theorem fixedPointsOrderIsoChainComponent_apply {a b : ℝ}
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf_le : ∀ z, f z ≤ z)
    (hgap : ∀ u v : Function.fixedPoints f, u < v → ∃ z ∈ Set.Ioo u.1 v.1, f z < z)
    (u : Function.fixedPoints f) :
    fixedPointsOrderIsoChainComponent hf_cont hf_mono hf_le hgap u =
      Quotient.mk (chainSetoid f)
        ⟨u.1, (chainRecurrentSet_eq_fixedPoints_of_monotone hf_mono).symm ▸ u.2⟩ := rfl

/-- Application of `(PaperLib.Dynamics.fixedPointsOrderIsoChainComponent ...).symm` on a
quotient class. -/
@[simp]
theorem fixedPointsOrderIsoChainComponent_symm_apply {a b : ℝ}
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf_le : ∀ z, f z ≤ z)
    (hgap : ∀ u v : Function.fixedPoints f, u < v → ∃ z ∈ Set.Ioo u.1 v.1, f z < z)
    (x : chainRecurrentSet f) :
    (fixedPointsOrderIsoChainComponent hf_cont hf_mono hf_le hgap).symm
        (Quotient.mk (chainSetoid f) x) =
      ⟨x.1, (chainRecurrentSet_eq_fixedPoints_of_monotone hf_mono).subset x.2⟩ := rfl

/-- Any map `f : Set.Icc a b → Set.Icc a b` agreeing with the identity collapses `ChainComponent f`
to a subsingleton. -/
theorem chainComponent_eq_subsingleton_of_eq_id {a b : ℝ}
    {f : Set.Icc a b → Set.Icc a b} (hf : ∀ x, f x = x) :
    Subsingleton (ChainComponent f) := by
  have hf_eq : f = id := funext hf; subst hf_eq
  refine ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun x y ↦ ?_⟩
  rw [ChainComponent.mk_eq_mk_iff]
  have hle : ∀ u v : Set.Icc a b, u ≤ v → ChainLe (id : Set.Icc a b → Set.Icc a b) v u :=
    fun u v huv ↦ chainLe_of_le_of_continuous_monotone_le_id continuous_id monotone_id
      (fun _ ↦ le_rfl) rfl rfl huv
  have hsymm : ∀ u v : Set.Icc a b,
      ChainLe (id : Set.Icc a b → Set.Icc a b) u v ↔
      ChainLe (id : Set.Icc a b → Set.Icc a b) v u := fun u v ↦ by
    simpa only [Homeomorph.refl_apply, Homeomorph.refl_symm] using
      chainLe_symm_iff_of_compactSpace (Homeomorph.refl (Set.Icc a b)) u v
  rcases le_total x.1 y.1 with hxy | hyx
  · exact ⟨(hsymm x.1 y.1).mpr (hle x.1 y.1 hxy), hle x.1 y.1 hxy⟩
  · exact ⟨hle y.1 x.1 hyx, (hsymm y.1 x.1).mpr (hle y.1 x.1 hyx)⟩

/-- For the identity map on `Set.Icc a b`, `ChainComponent id` is a subsingleton. -/
theorem chainComponent_id_Icc (a b : ℝ) :
    Subsingleton (ChainComponent (id : Set.Icc a b → Set.Icc a b)) :=
  chainComponent_eq_subsingleton_of_eq_id fun _ ↦ rfl

end MonotoneIntervalMaps

/-! ### Hurley noncompact invariance lemmas -/

section HurleyInvariance

private lemma epsChain_repeat {X : Type*} [PseudoMetricSpace X] {f : X → X} {z : X} {ε : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → X) (hs0 : s 0 = z) (hsn : s (Fin.last n) = z)
    (hsstep : ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε) :
    ∀ q : ℕ, 1 ≤ q → ∃ s' : Fin (q * n + 1) → X,
      s' 0 = z ∧ s' (Fin.last (q * n)) = z ∧
      ∀ i : Fin (q * n), dist (f (s' i.castSucc)) (s' i.succ) < ε := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero =>
      have hmul : (0 + 1) * n = n := one_mul n
      let u : Fin ((0 + 1) * n + 1) → X := fun j ↦
        s ⟨j.1, Nat.lt_of_lt_of_eq j.2 (by rw [hmul])⟩
      have h_last : (⟨(Fin.last ((0 + 1) * n)).1,
          Nat.lt_of_lt_of_eq (Fin.last ((0 + 1) * n)).2 (by rw [hmul])⟩ : Fin (n + 1)) =
          Fin.last n := Fin.ext (by simp [hmul])
      refine ⟨u, hs0, (congrArg s h_last).trans hsn, fun i ↦ ?_⟩
      let k : Fin n := ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmul⟩
      have h1 : (⟨i.castSucc.1, Nat.lt_of_lt_of_eq i.castSucc.2 (by rw [hmul])⟩ :
          Fin (n + 1)) = k.castSucc := rfl
      have h2 : (⟨i.succ.1, Nat.lt_of_lt_of_eq i.succ.2 (by rw [hmul])⟩ :
          Fin (n + 1)) = k.succ := rfl
      have hstep := hsstep k
      rwa [← h1, ← h2] at hstep
    | succ q =>
      obtain ⟨s', hs'0, hs'n, hs'step⟩ := ih (by omega)
      have hmul : (q + 1 + 1) * n = (q + 1) * n + n := Nat.succ_mul (q + 1) n
      let u : Fin ((q + 1 + 1) * n + 1) → X := fun j ↦
        if h : j.1 ≤ (q + 1) * n then s' ⟨j.1, by omega⟩
        else s ⟨j.1 - (q + 1) * n, by omega⟩
      refine ⟨u, by simp [u, hs'0], ?_, fun i ↦ ?_⟩
      · have hnot : ¬ ((q + 1 + 1) * n ≤ (q + 1) * n) := by omega
        simp only [u, Fin.val_last, hnot, ↓reduceDIte]
        exact (congrArg s (Fin.ext (by simp [hmul]) :
          (⟨(q + 1 + 1) * n - (q + 1) * n, by omega⟩ : Fin (n + 1)) = Fin.last n)).trans hsn
      · by_cases hi_lt : i.1 < (q + 1) * n
        · have hc : i.castSucc.1 ≤ (q + 1) * n := by simp [Fin.val_castSucc]; omega
          have hs : i.succ.1 ≤ (q + 1) * n := by simp [Fin.val_succ]; omega
          simp only [u, hc, hs, ↓reduceDIte]; exact hs'step ⟨i.1, hi_lt⟩
        · by_cases hi_eq : i.1 = (q + 1) * n
          · have hc : i.castSucc.1 ≤ (q + 1) * n := by simp [Fin.val_castSucc, hi_eq]
            have hs : ¬ i.succ.1 ≤ (q + 1) * n := by simp [Fin.val_succ, hi_eq]
            simp only [u, hc, hs, ↓reduceDIte]
            have h1 : (⟨i.castSucc.1, by omega⟩ : Fin ((q + 1) * n + 1)) =
                Fin.last ((q + 1) * n) := Fin.ext (by simp [hi_eq])
            have h2 : (⟨i.succ.1 - (q + 1) * n, by omega⟩ : Fin (n + 1)) =
                (⟨0, hn⟩ : Fin n).succ := Fin.ext (by simp [hi_eq])
            rw [h1, hs'n, ← hs0, h2]; exact hsstep ⟨0, hn⟩
          · have hc : ¬ i.castSucc.1 ≤ (q + 1) * n := by simp [Fin.val_castSucc]; omega
            have hs : ¬ i.succ.1 ≤ (q + 1) * n := by simp [Fin.val_succ]; omega
            simp only [u, hc, hs, ↓reduceDIte]
            let k : Fin n := ⟨i.1 - (q + 1) * n, by have := i.2; omega⟩
            have h1 : (⟨i.castSucc.1 - (q + 1) * n, by omega⟩ : Fin (n + 1)) = k.castSucc :=
              Fin.ext (by simp [k])
            have h2 : (⟨i.succ.1 - (q + 1) * n, by omega⟩ : Fin (n + 1)) = k.succ :=
              Fin.ext (by simp [k, Fin.val_succ]; omega)
            rw [h1, h2]; exact hsstep k

private lemma mem_chainRecurrentSet_of_subseq_pred {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {x w : X} {ε : ℕ → ℝ} (hε_tend : Tendsto ε atTop (𝓝 0))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (s : ∀ k, Fin (n k + 1) → X) (hs0 : ∀ k, s k 0 = x)
    (hsn : ∀ k, s k (Fin.last (n k)) = x)
    (hsstep : ∀ k (i : Fin (n k)), dist (f (s k i.castSucc)) (s k i.succ) < ε k)
    (hw : Tendsto (fun k ↦ s k ⟨n k - 1, by have := hn k; omega⟩) atTop (𝓝 w)) :
    w ∈ chainRecurrentSet f ∧ f w = x := by
  let y : ℕ → X := fun k ↦ s k ⟨n k - 1, by have := hn k; omega⟩
  have hfy_x : Tendsto (fun k ↦ f (y k)) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hε_tend η hη] with k hk
    have hstep := hsstep k ⟨n k - 1, by have := hn k; omega⟩
    have hcs : (⟨n k - 1, by have := hn k; omega⟩ : Fin (n k)).castSucc =
        ⟨n k - 1, by have := hn k; omega⟩ := rfl
    have hsc : (⟨n k - 1, by have := hn k; omega⟩ : Fin (n k)).succ = Fin.last (n k) :=
      Fin.ext (by simp; have := hn k; omega)
    rw [hcs, hsc, hsn k] at hstep
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_le_of_lt dist_nonneg hstep)] at hk
    exact hstep.trans hk
  have hfw : f w = x := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hw) hfy_x
  refine ⟨(mem_chainRecurrentSet_iff_chainLe f w).mpr fun δ hδ ↦ ?_, hfw⟩
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_nhds.mp hε_tend (δ / 2) (half_pos hδ)).exists_forall_of_atTop
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_nhds.mp hw (δ / 2) (half_pos hδ)).exists_forall_of_atTop
  let k : ℕ := max K₁ K₂
  have hk_step : ε k < δ / 2 := by
    have hk1 := hK₁ k (le_max_left K₁ K₂)
    have hpos : 0 < ε k := lt_of_le_of_lt dist_nonneg (hsstep k ⟨0, hn k⟩)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at hk1
  have hnk := hn k
  let t : Fin (n k + 1) → X := fun j ↦
    if _ : j.1 = 0 then w else s k ⟨j.1 - 1, by have := j.2; omega⟩
  have ht0 : t 0 = w := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have htn : t (Fin.last (n k)) = y k :=
    dite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) (by omega)
  refine epsChain_replace_end (half_lt_self hδ).le (by linarith)
    ⟨n k, hnk, t, ht0, htn, fun i ↦ ?_⟩ (hK₂ k (le_max_right K₁ K₂))
  by_cases hi0 : i.1 = 0
  · have hcs : t i.castSucc = w := dite_eq_left_iff.mpr fun h ↦ absurd (by simpa using hi0) h
    have hsc : t i.succ = s k 0 :=
      (dite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.val_succ])).trans
        (congrArg (s k) (Fin.ext (by simp [Fin.val_succ, hi0])))
    rw [hcs, hsc, hs0 k, hfw, dist_self]; exact half_pos hδ
  · have hcs : t i.castSucc = s k ⟨i.1 - 1, by omega⟩ :=
      dite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hi0
    have hsc : t i.succ = s k ⟨i.1, by have := i.2; omega⟩ :=
      (dite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.val_succ])).trans
        (congrArg (s k) (Fin.ext (by simp [Fin.val_succ])))
    let j : Fin (n k) := ⟨i.1 - 1, by omega⟩
    have h1 : (⟨i.1 - 1, by omega⟩ : Fin (n k + 1)) = j.castSucc := Fin.ext (by simp [j])
    have h2 : (⟨i.1, by have := i.2; omega⟩ : Fin (n k + 1)) = j.succ :=
      Fin.ext (by simp [j]; omega)
    rw [hcs, hsc, h1, h2]; exact (hsstep k j).trans hk_step

/-- For any continuous map `f : X → X` on a pseudometric space, `chainRecurrentSet f` is
forward invariant: `f '' chainRecurrentSet f ⊆ chainRecurrentSet f`. -/
theorem image_chainRecurrentSet_subset_of_continuous {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hf : Continuous f) :
    f '' chainRecurrentSet f ⊆ chainRecurrentSet f := by
  rintro _ ⟨x, hx, rfl⟩; exact (ChainLe.map_self_of_continuous hf hx).2

/-- **Hurley invariance (item (a))**: for a continuous proper map `f : X → X` on a metric space,
`f '' chainRecurrentSet f = chainRecurrentSet f`. -/
theorem image_chainRecurrentSet_eq_of_isProperMap {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (hprop : IsProperMap f) :
    f '' chainRecurrentSet f = chainRecurrentSet f := by
  refine Set.Subset.antisymm (image_chainRecurrentSet_subset_of_continuous hf) fun x hx ↦ ?_
  have hcr : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X, s 0 = x ∧ s (Fin.last n) = x ∧
      ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ (mem_chainRecurrentSet_iff_chainLe f x).mp hx (1 / ((k : ℝ) + 1)) (by positivity)
  choose n hn s hs0 hsn hsstep using hcr
  let y : ℕ → X := fun k ↦ s k ⟨n k - 1, by have := hn k; omega⟩
  have hfy_tend : Tendsto (fun k ↦ f (y k)) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hstep := hsstep k ⟨n k - 1, by have := hn k; omega⟩
    have hcs : (⟨n k - 1, by have := hn k; omega⟩ : Fin (n k)).castSucc =
        ⟨n k - 1, by have := hn k; omega⟩ := rfl
    have hsc : (⟨n k - 1, by have := hn k; omega⟩ : Fin (n k)).succ = Fin.last (n k) :=
      Fin.ext (by simp; have := hn k; omega)
    rw [hcs, hsc, hsn k] at hstep
    exact hstep.trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hK)
  have hpre_comp : IsCompact (f ⁻¹' insert x (Set.range (fun k ↦ f (y k)))) :=
    hprop.isCompact_preimage hfy_tend.isCompact_insert_range
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hpre_comp.isSeqCompact fun k ↦
    Set.mem_insert_of_mem x ⟨k, rfl⟩
  obtain ⟨hw_cr, hfw⟩ := mem_chainRecurrentSet_of_subseq_pred hf
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    (fun j ↦ hn (φ j)) (fun j ↦ s (φ j)) (fun j ↦ hs0 (φ j)) (fun j ↦ hsn (φ j))
    (fun j i ↦ hsstep (φ j) i) hφ_tend
  exact ⟨w, hw_cr, hfw⟩

private lemma exists_delta_iterate_shadow {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : UniformContinuous f) :
    ∀ (m : ℕ) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ (p : Fin (m + 1) → X),
      (∀ i : Fin m, dist (f (p i.castSucc)) (p i.succ) < δ) →
      dist (f^[m] (p 0)) (p (Fin.last m)) < ε := by
  intro m
  induction m with
  | zero =>
    intro ε hε; exact ⟨1, one_pos, fun p _ ↦ by
      simpa only [Function.iterate_zero_apply, Fin.last_zero, dist_self] using hε⟩
  | succ m ih =>
    intro ε hε
    obtain ⟨η, hη_pos, hη_mod⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih hη_pos
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun p hp ↦ ?_⟩
    have hm_dist : dist (f^[m] (p 0)) (p (Fin.last m).castSucc) < η :=
      hδ₁ (fun j ↦ p j.castSucc) fun i ↦ by
        have h2 : (i.succ : Fin (m + 1)).castSucc = (i.castSucc : Fin (m + 1)).succ :=
          Fin.ext (by simp)
        rw [h2]; exact lt_of_lt_of_le (hp i.castSucc) (min_le_left _ _)
    have hf_dist : dist (f^[m + 1] (p 0)) (f (p (Fin.last m).castSucc)) < ε / 2 := by
      rw [Function.iterate_succ_apply']; exact hη_mod hm_dist
    have hlast_dist : dist (f (p (Fin.last m).castSucc)) (p (Fin.last (m + 1))) < ε / 2 := by
      have := lt_of_lt_of_le (hp (Fin.last m)) (min_le_right _ _)
      simpa only [Fin.succ_last] using this
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hf_dist hlast_dist).trans_eq (add_halves ε))

/-- **Hurley invariance (item (b))**: for any uniformly continuous self-map `f : X → X` on a
pseudometric space and every `n ≥ 1`, `chainRecurrentSet (f^[n]) = chainRecurrentSet f`. -/
theorem chainRecurrentSet_iterate_eq_of_uniformContinuous {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hf : UniformContinuous f) {n : ℕ} (hn : 1 ≤ n) :
    chainRecurrentSet (f^[n]) = chainRecurrentSet f := by
  ext x; rw [mem_chainRecurrentSet_iff_chainLe, mem_chainRecurrentSet_iff_chainLe]
  refine ⟨fun hxn ε hε ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨m, hm, s, hs0, hsn, hsstep⟩ := hxn ε hε
    have step : ∀ a b : X, dist (f^[n] a) b < ε →
        ∃ t : Fin (n + 1) → X, t 0 = a ∧ t (Fin.last n) = b ∧
          ∀ j : Fin n, dist (f (t j.castSucc)) (t j.succ) < ε := fun a b hab ↦ by
      let t : Fin (n + 1) → X := fun j ↦ if j = Fin.last n then b else f^[j.1] a
      have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
      refine ⟨t, by simp [t, h0ne], by simp [t], fun j ↦ ?_⟩
      have hj_ne : j.castSucc ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this; omega
      rw [show t j.castSucc = f^[j.1] a by simp [t, hj_ne]]
      by_cases hlast : j.succ = Fin.last n
      · rw [show t j.succ = b by simp [t, hlast]]
        have hj_eq : j.1 + 1 = n := by
          have := congrArg Fin.val hlast; simpa only [Fin.val_succ, Fin.val_last] using this
        have hf_eq : f (f^[j.1] a) = f^[n] a := by
          rw [← Function.iterate_succ_apply' f j.1 a, Nat.succ_eq_add_one, hj_eq]
        rwa [hf_eq]
      · rw [show t j.succ = f^[j.1 + 1] a by simp [t, hlast],
          Function.iterate_succ_apply' f j.1 a, dist_self]; exact hε
    have hpref : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ m,
        ∃ r : ℕ, 1 ≤ r ∧ ∃ t : Fin (r + 1) → X,
          t 0 = s 0 ∧ t (Fin.last r) = s ⟨k, Nat.lt_succ_of_le hk⟩ ∧
          ∀ j : Fin r, dist (f (t j.castSucc)) (t j.succ) < ε := by
      intro k hk_pos
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk_le
        rcases eq_or_lt_of_le hk_pos with hk1 | _
        · have hk0 : k = 0 := by omega
          have hm_pos : 0 < m := hm
          have h0 : dist (f^[n] (s 0)) (s ⟨k + 1, Nat.lt_succ_of_le hk_le⟩) < ε := by
            have hstep := hsstep ⟨0, hm_pos⟩
            have h1 : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := rfl
            have h2 : (⟨0, hm_pos⟩ : Fin m).succ = ⟨k + 1, Nat.lt_succ_of_le hk_le⟩ :=
              Fin.ext (by simp [hk0])
            rwa [h1, h2] at hstep
          obtain ⟨t, ht0, htn, htstep⟩ := step _ _ h0
          exact ⟨n, hn, t, ht0, htn, htstep⟩
        · obtain ⟨r₁, hr₁, t₁, ht10, ht1n, ht1step⟩ := ih (by omega) (Nat.le_of_succ_le hk_le)
          have h0 : dist (f^[n] (s ⟨k, by omega⟩)) (s ⟨k + 1, Nat.lt_succ_of_le hk_le⟩) < ε := by
            have hstep := hsstep ⟨k, by omega⟩
            have h1 : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
            have h2 : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, Nat.lt_succ_of_le hk_le⟩ := rfl
            rwa [h1, h2] at hstep
          obtain ⟨t₂, ht20, ht2n, ht2step⟩ := step _ _ h0
          exact epsChain_trans ⟨r₁, hr₁, t₁, ht10, ht1n, ht1step⟩ ⟨n, hn, t₂, ht20, ht2n, ht2step⟩
    obtain ⟨r, hr, t, ht0, htn, htstep⟩ := hpref m hm le_rfl
    exact ⟨r, hr, t, ht0.trans hs0, by rw [htn]; exact hsn, htstep⟩
  · obtain ⟨δ, hδ_pos, hδ_shadow⟩ := exists_delta_iterate_shadow hf n hε
    obtain ⟨m, hm, s, hs0, hsn, hsstep⟩ := hx δ hδ_pos
    obtain ⟨s', hs'0, hs'n, hs'step⟩ := epsChain_repeat hm s hs0 hsn hsstep n hn
    let t : Fin (m + 1) → X := fun j ↦ s' ⟨j.1 * n, by nlinarith [j.2]⟩
    have htm : t (Fin.last m) = x := (congrArg s' (Fin.ext (by simp; ring) :
      (⟨(Fin.last m).1 * n, by nlinarith⟩ : Fin (n * m + 1)) = Fin.last (n * m))).trans hs'n
    refine ⟨m, hm, t, by simp [t, hs'0], htm, fun i ↦ ?_⟩
    let p : Fin (n + 1) → X := fun j ↦ s' ⟨i.1 * n + j.1, by nlinarith [i.2, j.2]⟩
    have hp0 : p 0 = t i.castSucc := rfl
    have hpn : p (Fin.last n) = t i.succ := by
      dsimp [p, t]; congr 1; ext; simp; ring
    rw [← hp0, ← hpn]
    refine hδ_shadow p fun k ↦ ?_
    have hk_bound : i.1 * n + k.1 < n * m := by
      have hi1 : i.1 + 1 ≤ m := i.2; have hk1 : k.1 + 1 ≤ n := k.2; nlinarith
    let idx : Fin (n * m) := ⟨i.1 * n + k.1, hk_bound⟩
    have h1 : (⟨i.1 * n + k.castSucc.1, by nlinarith [i.2, k.castSucc.2]⟩ : Fin (n * m + 1)) =
        idx.castSucc := Fin.ext (by simp [idx])
    have h2 : (⟨i.1 * n + k.succ.1, by nlinarith [i.2, k.succ.2]⟩ : Fin (n * m + 1)) =
        idx.succ := Fin.ext (by simp [idx]; omega)
    simpa only [p, h1, h2] using hs'step idx

/-- **Hurley invariance (item (c))**: on a locally compact metric space, if `f : X → X` is
continuous and `chainRecurrentSet f` is compact, then `f '' chainRecurrentSet f =
chainRecurrentSet f`. -/
theorem image_chainRecurrentSet_eq_of_locallyCompact_isCompact {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {f : X → X} (hf : Continuous f)
    (hCR : IsCompact (chainRecurrentSet f)) :
    f '' chainRecurrentSet f = chainRecurrentSet f := by
  refine Set.Subset.antisymm (image_chainRecurrentSet_subset_of_continuous hf) fun x hx ↦ ?_
  let K : Set X := chainRecurrentSet f
  obtain ⟨r, hr_pos, hr_comp⟩ := hCR.exists_isCompact_cthickening
  let V : Set X := Metric.thickening r K
  have hclV_comp : IsCompact (closure V) := hr_comp.of_isClosed_subset isClosed_closure
    (Metric.isClosed_cthickening.closure_subset_iff.mpr (Metric.thickening_subset_cthickening r K))
  let W : Set X := V ∩ f ⁻¹' Metric.thickening (r / 2) K
  have hKW : K ⊆ W := fun u hu ↦
    ⟨Metric.self_subset_thickening hr_pos K hu,
      Metric.self_subset_thickening (half_pos hr_pos) K
        (image_chainRecurrentSet_subset_of_continuous hf ⟨u, hu, rfl⟩)⟩
  have hstay : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, 1 ≤ n → ∀ s : Fin (n + 1) → X,
      s 0 = x → s (Fin.last n) = x →
      (∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < 1 / ((k : ℝ) + 1)) →
      ∀ j : Fin (n + 1), s j ∈ W := by
    by_contra hno; push Not at hno
    choose k hk_ge n _ s hs0 hsn hsstep hbad using fun m ↦ hno (max m (Nat.ceil (2 / r) + 1))
    have hsub_lt : ∀ m : ℕ, (1 : ℝ) / ((k m : ℝ) + 1) < r / 2 := fun m ↦ by
      have hk1 : (Nat.ceil (2 / r) : ℝ) + 1 ≤ (k m : ℝ) :=
        by exact_mod_cast (le_max_right m _).trans (hk_ge m)
      have hc : 2 / r ≤ (Nat.ceil (2 / r) : ℝ) := Nat.le_ceil (2 / r)
      calc (1 : ℝ) / ((k m : ℝ) + 1) < 1 / (2 / r) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
        _ = r / 2 := by rw [one_div_div]
    have hj_ex : ∀ m : ℕ, ∃ j : ℕ, ∃ hjn : j ≤ n m, s m ⟨j, Nat.lt_succ_of_le hjn⟩ ∉ W :=
      fun m ↦ let ⟨j, hj⟩ := hbad m; ⟨j.1, Nat.le_of_lt_succ j.2, hj⟩
    classical
    let jm : ℕ → ℕ := fun m ↦ Nat.find (hj_ex m)
    have hjm_le : ∀ m, jm m ≤ n m := fun m ↦ (Nat.find_spec (hj_ex m)).1
    have hjm_notW : ∀ m, s m ⟨jm m, Nat.lt_succ_of_le (hjm_le m)⟩ ∉ W :=
      fun m ↦ (Nat.find_spec (hj_ex m)).2
    have hjm_pos : ∀ m, 1 ≤ jm m := fun m ↦ by
      by_contra h0; have hzero : jm m = 0 := by omega
      apply hjm_notW m
      rw [(congrArg (s m) (Fin.ext (by simp [hzero]) :
        (⟨jm m, Nat.lt_succ_of_le (hjm_le m)⟩ : Fin (n m + 1)) = 0)).trans (hs0 m)]
      exact hKW hx
    have hjm_lt : ∀ m, jm m < n m := fun m ↦ by
      by_contra hge; have heq : jm m = n m := le_antisymm (hjm_le m) (le_of_not_gt hge)
      apply hjm_notW m
      rw [(congrArg (s m) (Fin.ext (by simp [heq]) :
        (⟨jm m, Nat.lt_succ_of_le (hjm_le m)⟩ : Fin (n m + 1)) = Fin.last (n m))).trans (hsn m)]
      exact hKW hx
    let z : ℕ → X := fun m ↦ s m ⟨jm m, Nat.lt_succ_of_le (hjm_le m)⟩
    have hz_inV : ∀ m, z m ∈ V := fun m ↦ by
      have hprev_mem : s m ⟨jm m - 1, by have := hjm_pos m; have := hjm_le m; omega⟩ ∈ W := by
        by_contra hprev_bad
        exact Nat.find_min (hj_ex m) (show jm m - 1 < jm m by have := hjm_pos m; omega)
          ⟨by have := hjm_le m; omega, hprev_bad⟩
      obtain ⟨w₀, hw₀K, hw₀_dist⟩ := Metric.mem_thickening_iff.mp hprev_mem.2
      let i : Fin (n m) := ⟨jm m - 1, by have := hjm_pos m; have := hjm_lt m; omega⟩
      have h1 : i.castSucc = ⟨jm m - 1, by have := hjm_pos m; have := hjm_le m; omega⟩ := rfl
      have h2 : i.succ = ⟨jm m, Nat.lt_succ_of_le (hjm_le m)⟩ :=
        Fin.ext (by simp [i]; have := hjm_pos m; omega)
      have hstep_prev := hsstep m i; rw [h1, h2] at hstep_prev
      refine Metric.mem_thickening_iff.mpr ⟨w₀, hw₀K, ?_⟩
      have htri := dist_triangle (z m)
        (f (s m ⟨jm m - 1, by have := hjm_pos m; have := hjm_le m; omega⟩)) w₀
      rw [dist_comm (z m) (f _)] at htri
      linarith [hsub_lt m]
    have hfz_not : ∀ m, f (z m) ∉ Metric.thickening (r / 2) K := fun m hmem ↦
      hjm_notW m ⟨hz_inV m, hmem⟩
    obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hclV_comp.isSeqCompact fun m ↦ subset_closure (hz_inV m)
    have hkm_tend : Tendsto (fun j ↦ (1 : ℝ) / ((k (φ j) : ℝ) + 1)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
      refine Filter.eventually_atTop.mpr ⟨M, fun j hj ↦ ?_⟩
      have hM_le : M ≤ k (φ j) := (hj.trans (hφ_mono.id_le j)).trans
        ((le_max_left _ _).trans (hk_ge (φ j)))
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k (φ j) : ℝ) + 1))]
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hM_le 1)).trans_lt hM
    have hxz : ChainLe f x w := fun ε hε ↦ by
      obtain ⟨J₁, hJ₁⟩ :=
        (Metric.tendsto_nhds.mp hkm_tend (ε / 2) (half_pos hε)).exists_forall_of_atTop
      obtain ⟨J₂, hJ₂⟩ :=
        (Metric.tendsto_nhds.mp hφ_tend (ε / 2) (half_pos hε)).exists_forall_of_atTop
      let j : ℕ := max J₁ J₂; let m : ℕ := φ j; let p : ℕ := jm m
      have hkm_lt : (1 : ℝ) / ((k m : ℝ) + 1) < ε / 2 := by
        have hj1 := hJ₁ j (le_max_left J₁ J₂)
        rwa [Real.dist_eq, sub_zero,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k m : ℝ) + 1))] at hj1
      have hp_le : p ≤ n m := hjm_le m
      refine epsChain_replace_end (half_lt_self hε).le (add_halves ε).le
        ⟨p, hjm_pos m, fun l ↦ s m ⟨l.1, by have := l.2; omega⟩, hs0 m, rfl,
          fun i ↦ (hsstep m ⟨i.1, by have := i.2; omega⟩).trans hkm_lt⟩
        (hJ₂ j (le_max_right J₁ J₂))
    have hzx : ChainLe f w x := fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ_mod⟩ :=
        Metric.continuousAt_iff.mp (hf.continuousAt (x := w)) (ε / 2) (half_pos hε)
      obtain ⟨J₁, hJ₁⟩ :=
        (Metric.tendsto_nhds.mp hkm_tend (ε / 2) (half_pos hε)).exists_forall_of_atTop
      obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_nhds.mp hφ_tend δ hδ_pos).exists_forall_of_atTop
      let j : ℕ := max J₁ J₂; let m : ℕ := φ j; let p : ℕ := jm m; let q : ℕ := n m - p
      have hkm_lt : (1 : ℝ) / ((k m : ℝ) + 1) < ε / 2 := by
        have hj1 := hJ₁ j (le_max_left J₁ J₂)
        rwa [Real.dist_eq, sub_zero,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k m : ℝ) + 1))] at hj1
      have hfw_fz : dist (f w) (f (z m)) < ε / 2 := by
        rw [dist_comm]; exact hδ_mod (hJ₂ j (le_max_right J₁ J₂))
      have hq_pos : 1 ≤ q := by have := hjm_lt m; omega
      let t : Fin (q + 1) → X := fun l ↦ s m ⟨p + l.1, by have := l.2; omega⟩
      have htn : t (Fin.last q) = x := (congrArg (s m) (Fin.ext (by simp [q]; omega) :
        (⟨p + (Fin.last q).1, by simp [q]; omega⟩ : Fin (n m + 1)) = Fin.last (n m))).trans (hsn m)
      refine epsChain_replace_start (half_lt_self hε).le (add_halves ε).le hfw_fz
        ⟨q, hq_pos, t, rfl, htn, fun i ↦ ?_⟩
      let idx : Fin (n m) := ⟨p + i.1, by have := i.2; omega⟩
      have h1 : (⟨p + i.castSucc.1, by omega⟩ : Fin (n m + 1)) = idx.castSucc := rfl
      have h2 : (⟨p + i.succ.1, by omega⟩ : Fin (n m + 1)) = idx.succ :=
        Fin.ext (by simp [idx]; omega)
      have hstep_idx := hsstep m idx; rw [← h1, ← h2] at hstep_idx
      exact hstep_idx.trans hkm_lt
    have hw_cr : w ∈ K := (mem_chainRecurrentSet_iff_chainLe f w).mpr (hzx.trans hxz)
    have hfw_mem : f w ∈ Metric.thickening (r / 2) K :=
      Metric.self_subset_thickening (half_pos hr_pos) K
        (image_chainRecurrentSet_subset_of_continuous hf ⟨w, hw_cr, rfl⟩)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      ((hf.continuousAt.tendsto.comp hφ_tend).eventually
        (Metric.isOpen_thickening.mem_nhds hfw_mem))
    exact hfz_not (φ J) (hJ J le_rfl)
  obtain ⟨k₀, hk₀⟩ := hstay
  have hcr : ∀ j : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X, s 0 = x ∧ s (Fin.last n) = x ∧
      (∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < 1 / (((j + k₀ : ℕ) : ℝ) + 1)) ∧
      s ⟨n - 1, by omega⟩ ∈ closure V := by
    intro j
    obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ :=
      (mem_chainRecurrentSet_iff_chainLe f x).mp hx (1 / (((j + k₀ : ℕ) : ℝ) + 1)) (by positivity)
    exact ⟨n, hn, s, hs0, hsn, hsstep, subset_closure
      (hk₀ (j + k₀) (Nat.le_add_left k₀ j) n hn s hs0 hsn hsstep ⟨n - 1, by omega⟩).1⟩
  choose n hn s hs0 hsn hsstep hy_cl using hcr
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hclV_comp.isSeqCompact hy_cl
  obtain ⟨hw_cr, hfw⟩ := mem_chainRecurrentSet_of_subseq_pred hf
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      ((tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop))
    (fun j ↦ hn (φ j)) (fun j ↦ s (φ j)) (fun j ↦ hs0 (φ j)) (fun j ↦ hsn (φ j))
    (fun j i ↦ hsstep (φ j) i) hφ_tend
  exact ⟨w, hw_cr, hfw⟩

end HurleyInvariance

/-! ### Compact-locus Cantor obstruction -/

section CompactLocusCantorObstruction

/-- **Compact-Locus Dense-Order Obstruction**: on an arbitrary (possibly noncompact) metric space
`X`, no compact subset `J ⊆ chainRecurrentSet f` of a continuous map `f : X → X` can induce a
nontrivial, linearly and densely ordered quotient `ChainComponentOn f J hJ_sub`. -/
theorem not_denselyOrdered_chainComponentOn_of_isCompact {X : Type*} [MetricSpace X]
    {f : X → X} (hf : Continuous f) {J : Set X} (hJ_comp : IsCompact J)
    (hJ_sub : J ⊆ chainRecurrentSet f)
    (h_total : ∀ a b : ChainComponentOn f J hJ_sub, a ≤ b ∨ b ≤ a)
    (h_dense : ∀ a b : ChainComponentOn f J hJ_sub, a < b → ∃ c, a < c ∧ c < b)
    (h_nt : Nontrivial (ChainComponentOn f J hJ_sub)) : False := by
  classical
  have hJ_space : CompactSpace J := isCompact_iff_compactSpace.mp hJ_comp
  obtain ⟨ℬ, hℬ_count, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis J
  have hℬ_sub : Countable ℬ := hℬ_count.to_subtype
  let ClopenTrap : Type _ :=
    { S : Finset ℬ // IsClopen (⋃ B ∈ S, B.1) ∧
      ∀ u ∈ (⋃ B ∈ S, B.1), ∀ v : J, ChainLe f u.1 v.1 → v ∈ (⋃ B ∈ S, B.1) }
  have hCT_count : Countable ClopenTrap := inferInstance
  have hCT_ne : Nonempty ClopenTrap :=
    ⟨∅, by
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact isClopen_empty,
      by simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true]⟩
  obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat ClopenTrap
  let C : ℕ → Set J := fun k ↦ ⋃ B ∈ (φ k).1, B.1
  let term : ℕ → J → ℝ := fun k z ↦ (if z ∈ C k then (0 : ℝ) else 2) / (3 : ℝ) ^ (k + 1)
  have hterm_nn : ∀ k (z : J), 0 ≤ term k z := fun k z ↦ by dsimp [term]; split_ifs <;> positivity
  have hterm_le : ∀ k (z : J), term k z ≤ (2 : ℝ) / (3 : ℝ) ^ (k + 1) := fun k z ↦ by
    dsimp [term]; split_ifs <;> exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hgeom_sum : Summable fun k : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (k + 1) := by
    have h : Summable fun k : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ)
    exact h.congr fun k ↦ by rw [div_pow, one_pow, pow_succ']; ring
  have hterm_cont : ∀ k : ℕ, Continuous (term k) := fun k ↦ by
    refine Continuous.div_const ?_ _; rw [continuous_def]; intro U _
    by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h2 : (2 : ℝ) ∈ U
    · rw [show (fun z : J ↦ if z ∈ C k then (0 : ℝ) else 2) ⁻¹' U = Set.univ by
        ext z; by_cases hz : z ∈ C k <;> simp [hz, h0, h2]]; exact isOpen_univ
    · rw [show (fun z : J ↦ if z ∈ C k then (0 : ℝ) else 2) ⁻¹' U = C k by
        ext z; by_cases hz : z ∈ C k <;> simp [hz, h0, h2]]; exact (φ k).2.1.isOpen
    · rw [show (fun z : J ↦ if z ∈ C k then (0 : ℝ) else 2) ⁻¹' U = (C k)ᶜ by
        ext z; by_cases hz : z ∈ C k <;> simp [hz, h0, h2]]; exact (φ k).2.1.isClosed.isOpen_compl
    · rw [show (fun z : J ↦ if z ∈ C k then (0 : ℝ) else 2) ⁻¹' U = ∅ by
        ext z; by_cases hz : z ∈ C k <;> simp [hz, h0, h2]]; exact isOpen_empty
  let L : J → ℝ := fun z ↦ ∑' k : ℕ, term k z
  have hL_sum : ∀ z : J, Summable fun k : ℕ ↦ term k z :=
    fun z ↦ Summable.of_nonneg_of_le (fun k ↦ hterm_nn k z) (fun k ↦ hterm_le k z) hgeom_sum
  have hL_cont : Continuous L := continuous_tsum hterm_cont hgeom_sum fun k z ↦ by
    rw [Real.norm_of_nonneg (hterm_nn k z)]; exact hterm_le k z
  have hL_chain : ∀ u v : J, ChainLe f u.1 v.1 → L v ≤ L u := fun u v huv ↦
    Summable.tsum_mono (hL_sum v) (hL_sum u) fun k ↦ by
      dsimp [term]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases hu : u ∈ C k
      · have hv : v ∈ C k := (φ k).2.2 u hu v huv; simp [hu, hv]
      · split_ifs <;> norm_num
  have hL_digits : ∀ z : J, ∃ d : ℕ → Fin 3, (∀ k, d k ≠ 1) ∧
      (∀ k, (d k = 0 ↔ z ∈ C k) ∧ (d k = 2 ↔ z ∉ C k)) ∧ L z = Real.ofDigits d := fun z ↦ by
    let d : ℕ → Fin 3 := fun k ↦ if z ∈ C k then 0 else 2
    refine ⟨d, fun k ↦ by dsimp [d]; split_ifs <;> decide,
      fun k ↦ by dsimp [d]; split_ifs with hz <;> simp [hz], ?_⟩
    simp only [L, Real.ofDigits, Real.ofDigitsTerm]
    exact tsum_congr fun k ↦ by dsimp [term, d]; split_ifs <;> simp [div_eq_mul_inv]
  have hL_cantor : L '' Set.univ ⊆ cantorSet := by
    rintro _ ⟨z, _, rfl⟩
    obtain ⟨d, hd_ne1, _, hd_eq⟩ := hL_digits z
    rw [hd_eq]; exact ofDigits_zero_two_sequence_mem_cantorSet hd_ne1
  have hL_sep : ∀ x y : J, ¬ ChainLe f x.1 y.1 → L x ≠ L y := by
    intro x y hnot heq; rw [chainLe_iff] at hnot; push Not at hnot
    obtain ⟨ε, hε_pos, hno⟩ := hnot
    let A : Set J := (Subtype.val : J → X) ⁻¹' chainReachSet f x.1 ε
    have hA_clopen : IsClopen A :=
      isClopen_subtype_chainReachSet_inter_chainRecurrentSet hf hJ_sub x.1 ε
    have hcover_ex : ∀ z ∈ A, ∃ B : ℬ, z ∈ B.1 ∧ B.1 ⊆ A := fun z hz ↦ by
      obtain ⟨B, hB, hzB, hBA⟩ := hℬ_basis.mem_nhds_iff.mp (hA_clopen.isOpen.mem_nhds hz)
      exact ⟨⟨B, hB⟩, hzB, hBA⟩
    choose B hB_mem hB_sub using fun z : A ↦ hcover_ex z.1 z.2
    obtain ⟨t, ht⟩ := hA_clopen.isClosed.isCompact.elim_finite_subcover
      (fun z : A ↦ (B z).1) (fun z ↦ hℬ_basis.isOpen (B z).2)
      fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hB_mem ⟨z, hz⟩⟩
    let S : Finset ℬ := t.image B
    have hS_eq : (⋃ B' ∈ S, B'.1) = A := by
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun B' hB' ↦ ?_) fun z hz ↦ ?_
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB'; exact hB_sub w
      · obtain ⟨w, hwt, hzw⟩ := Set.mem_iUnion₂.mp (ht hz)
        exact Set.mem_iUnion₂.mpr ⟨B w, Finset.mem_image_of_mem B hwt, hzw⟩
    obtain ⟨k, hk⟩ := hφ_surj ⟨S, hS_eq ▸ hA_clopen, fun u hu v huv ↦ by
      rw [hS_eq] at hu ⊢
      exact mem_chainReachSet_iff.mpr
        (epsChain_trans (mem_chainReachSet_iff.mp hu) (huv ε hε_pos))⟩
    have hCk_eq : C k = A :=
      (congrArg (fun (s : ClopenTrap) ↦ ⋃ B' ∈ s.1, B'.1) hk).trans hS_eq
    have hxCk : x ∈ C k := by
      rw [hCk_eq]
      exact mem_chainReachSet_iff.mpr ((mem_chainRecurrentSet_iff_chainLe f x.1).mp
        (hJ_sub x.2) ε hε_pos)
    have hyCk : y ∉ C k := by
      rw [hCk_eq]; rintro ⟨n, hn, s, hs0, hsn, hsstep⟩
      obtain ⟨i, hi⟩ := hno n hn s hs0 hsn; exact not_lt_of_ge hi (hsstep i)
    obtain ⟨dx, hdx_ne1, hdx_prop, hdx_eq⟩ := hL_digits x
    obtain ⟨dy, hdy_ne1, hdy_prop, hdy_eq⟩ := hL_digits y
    have hdig_eq : dx = dy :=
      ofDigits_zero_two_sequence_unique hdx_ne1 hdy_ne1 (hdx_eq.symm.trans (heq.trans hdy_eq))
    have h0 : dx k = 0 := (hdx_prop k).1.mpr hxCk
    have h2 : dy k = 2 := (hdy_prop k).2.mpr hyCk
    rw [hdig_eq] at h0; rw [h0] at h2; exact absurd h2 (by decide)
  let instPO := instPartialOrderChainComponentOn f J hJ_sub
  let instLin : LinearOrder (ChainComponentOn f J hJ_sub) :=
    { le := instPO.le, lt := instPO.lt, le_refl := instPO.le_refl,
      le_trans := instPO.le_trans, le_antisymm := instPO.le_antisymm,
      lt_iff_le_not_ge := instPO.lt_iff_le_not_ge, le_total := h_total,
      toDecidableLE := Classical.decRel _ }
  have instDense : DenselyOrdered (ChainComponentOn f J hJ_sub) := ⟨h_dense⟩
  let φ_ord : ChainComponentOn f J hJ_sub → ℝ :=
    Quotient.lift L fun u v huv ↦ le_antisymm (hL_chain v u huv.2) (hL_chain u v huv.1)
  have hφ_strictMono : StrictMono φ_ord := fun a b hab ↦
    Quotient.inductionOn₂ a b (fun x y hlt ↦ by
      rw [ChainComponentOn.mk_lt_mk_iff] at hlt
      exact lt_of_le_of_ne (hL_chain y x hlt.1) (hL_sep x y hlt.2)) hab
  let π : J → ChainComponentOn f J hJ_sub := Quotient.mk (chainSetoidOn f J hJ_sub)
  have hπ_surj : Set.SurjOn π Set.univ Set.univ := fun c _ ↦
    Quotient.inductionOn c fun z ↦ ⟨z, Set.mem_univ z, rfl⟩
  exact not_strictMono_quotient_compact_to_cantorSet isCompact_univ hL_cont.continuousOn
    π hπ_surj φ_ord hφ_strictMono (fun _ _ ↦ rfl) hL_cantor

/-- **Compact-Locus Dense-Order Obstruction (Full Poset Form)**: on an arbitrary (possibly
noncompact) metric space `X`, if `f : X → X` is continuous and `chainRecurrentSet f` is compact,
then `ChainComponent f` cannot be a nontrivial, densely ordered linear order. -/
theorem not_denselyOrdered_chainComponent_of_isCompact_chainRecurrentSet {X : Type*}
    [MetricSpace X] {f : X → X} (hf : Continuous f) (hCR : IsCompact (chainRecurrentSet f))
    (h_total : ∀ a b : ChainComponent f, a ≤ b ∨ b ≤ a)
    (h_dense : ∀ a b : ChainComponent f, a < b → ∃ c, a < c ∧ c < b)
    (h_nt : Nontrivial (ChainComponent f)) : False := by
  let J : Set X := chainRecurrentSet f
  let e : ChainComponentOn f J Subset.rfl ≃o ChainComponent f :=
    { toFun := ChainComponentOn.toChainComponent f Subset.rfl
      invFun := Quotient.map (fun x ↦ ⟨x.1, x.2⟩) fun _ _ hxy ↦ hxy
      left_inv := fun a ↦ Quotient.inductionOn a fun _ ↦ rfl
      right_inv := fun b ↦ Quotient.inductionOn b fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Iff.rfl }
  obtain ⟨a, b, hab⟩ := h_nt
  exact not_denselyOrdered_chainComponentOn_of_isCompact hf hCR Subset.rfl
    (fun x y ↦ by simpa only [← e.le_iff_le] using h_total (e x) (e y))
    (fun x y hxy ↦ by
      obtain ⟨c, hac, hcb⟩ := h_dense (e x) (e y) (e.lt_iff_lt.mpr hxy)
      exact ⟨e.symm c, e.lt_iff_lt.mp (by simpa using hac), e.lt_iff_lt.mp (by simpa using hcb)⟩)
    ⟨⟨e.symm a, e.symm b, fun h ↦ hab (e.symm.injective h)⟩⟩

end CompactLocusCantorObstruction

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete noncompact properness and subsingleton witness: `id : ℝ → ℝ` is proper and
uniformly continuous, has `chainRecurrentSet id = Set.univ`, and collapses `ChainComponent id`
to a subsingleton. -/
theorem noncompactLyapunov_witness_id_real :
    IsProperMap (id : ℝ → ℝ) ∧ UniformContinuous (id : ℝ → ℝ) ∧
      chainRecurrentSet (id : ℝ → ℝ) = Set.univ ∧
      Subsingleton (ChainComponent (id : ℝ → ℝ)) := by
  have hchain : ∀ x y : ℝ, ChainLe (id : ℝ → ℝ) x y := fun x y ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (|y - x| / ε)
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have h0 : (0 : ℝ) ≤ |y - x| / ε := div_nonneg (abs_nonneg _) hε.le
        simp only [Nat.cast_zero] at hn; linarith
      · exact hpos
    let s : Fin (n + 1) → ℝ := fun j ↦ x + (j.1 : ℝ) * ((y - x) / n)
    have hsn : s (Fin.last n) = y := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      simp only [s, Fin.val_last]; field_simp; ring
    refine ⟨n, hn_pos, s, by simp [s], hsn, fun i ↦ ?_⟩
    change |s i.castSucc - s i.succ| < ε
    have hdiff : s i.castSucc - s i.succ = -((y - x) / n) := by
      simp only [s, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    rw [hdiff, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n)]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr <| by
      calc |y - x| = ε * (|y - x| / ε) := by field_simp
        _ < ε * n := mul_lt_mul_of_pos_left hn hε
  refine ⟨isProperMap_id, uniformContinuous_id, ?_,
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound ⟨hchain x.1 y.1, hchain y.1 x.1⟩⟩⟩
  ext x; simp only [mem_chainRecurrentSet_iff_chainLe, Set.mem_univ, iff_true]; exact hchain x x

/-- Concrete monotone interval witness: `x ↦ x ^ 2` on `Set.Icc (0 : ℝ) 1` satisfies
`Function.fixedPoints f ≃o ChainComponent f`, and its two fixed points `0 < 1` realize a strict
order relation in `ChainComponent f`. -/
theorem noncompactLyapunov_witness_unitInterval_sq :
    let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun x ↦ ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
    ∃ e : Function.fixedPoints f ≃o ChainComponent f,
      ∃ (u v : Function.fixedPoints f), u.1.1 = 0 ∧ v.1.1 = 1 ∧ e u < e v := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (continuous_subtype_val.pow 2) _
  have hf_mono : Monotone f := fun x y hxy ↦
    Subtype.coe_le_coe.mp (pow_le_pow_left₀ x.2.1 (Subtype.coe_le_coe.mp hxy) 2)
  have hf_le : ∀ z, f z ≤ z := fun z ↦
    Subtype.coe_le_coe.mp (by change z.1 ^ 2 ≤ z.1; nlinarith [z.2.1, z.2.2])
  have hfix_val : ∀ u : Function.fixedPoints f, u.1.1 = 0 ∨ u.1.1 = 1 := fun u ↦ by
    have hsq : u.1.1 ^ 2 = u.1.1 := congrArg Subtype.val u.2
    rcases mul_eq_zero.mp (by linarith : u.1.1 * (u.1.1 - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hgap : ∀ u v : Function.fixedPoints f, u < v → ∃ z ∈ Set.Ioo u.1 v.1, f z < z := by
    intro u v huv; have huv_val : u.1.1 < v.1.1 := Subtype.coe_lt_coe.mp huv
    rcases hfix_val u with hu0 | hu1 <;> rcases hfix_val v with hv0 | hv1
    · linarith
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨Subtype.coe_lt_coe.mp (by rw [hu0]; norm_num),
         Subtype.coe_lt_coe.mp (by rw [hv1]; norm_num)⟩,
        Subtype.coe_lt_coe.mp (by change (1 / 2 : ℝ) ^ 2 < 1 / 2; norm_num)⟩
    · linarith [u.1.2.2, v.1.2.1]
    · linarith
  let e := fixedPointsOrderIsoChainComponent hf_cont hf_mono hf_le hgap
  let u : Function.fixedPoints f := ⟨⟨0, le_rfl, zero_le_one⟩, Subtype.ext (by norm_num [f])⟩
  let v : Function.fixedPoints f := ⟨⟨1, zero_le_one, le_rfl⟩, Subtype.ext (by norm_num [f])⟩
  exact ⟨e, u, v, rfl, rfl, e.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp zero_lt_one)⟩

/-- Sharpness witness for Hurley's surjectivity lemmas: on the locally compact metric space
`ℝ × ℝ`, the continuous map
`f (x, y) := ((1 - min 1 (max 0 (y * max 1 x))) * (max 0 x + 1),
  min 1 (max 0 (y * max 1 x)) / max 1 x)`
has `(0, 0) ∈ chainRecurrentSet f` yet `(0, 0) ∉ f '' chainRecurrentSet f`. -/
theorem noncompactLyapunov_witness_noncompact_not_surjective :
    ∃ (f : ℝ × ℝ → ℝ × ℝ), Continuous f ∧
      ((0, 0) : ℝ × ℝ) ∈ chainRecurrentSet f ∧
      ((0, 0) : ℝ × ℝ) ∉ f '' chainRecurrentSet f := by
  let t : ℝ × ℝ → ℝ := fun p ↦ min 1 (max 0 (p.2 * max 1 p.1))
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((1 - t p) * (max 0 p.1 + 1), t p / max 1 p.1)
  have hm_pos : ∀ x : ℝ, 0 < max 1 x := fun x ↦ lt_of_lt_of_le one_pos (le_max_left 1 x)
  have hf_cont : Continuous f :=
    let ht := continuous_const.min (continuous_const.max
      (continuous_snd.mul (continuous_const.max continuous_fst)))
    ((continuous_const.sub ht).mul
      ((continuous_const.max continuous_fst).add continuous_const)).prodMk
      (ht.div (continuous_const.max continuous_fst) fun p ↦ (hm_pos p.1).ne')
  refine ⟨f, hf_cont, ?_, ?_⟩
  · rw [mem_chainRecurrentSet_iff_chainLe]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let m : ℕ := k + 2
    let s : Fin (m + 1) → ℝ × ℝ := fun j ↦
      if j = Fin.last m then (0, 0)
      else if j.1 = k + 1 then ((k + 1 : ℝ), 1 / ((k : ℝ) + 1)) else ((j.1 : ℝ), 0)
    have h0ne : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
    have hray : ∀ x : ℝ, 0 ≤ x → f (x, 0) = (x + 1, 0) := fun x hx ↦ by
      have ht0 : t (x, 0) = 0 := by simp [t]
      dsimp [f]; rw [ht0, sub_zero, one_mul, max_eq_right hx, zero_div]
    have htop : f ((k + 1 : ℝ), 1 / ((k : ℝ) + 1)) = (0, 1 / ((k : ℝ) + 1)) := by
      have hm1 : max 1 ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have ht1 : t ((k + 1 : ℝ), 1 / ((k : ℝ) + 1)) = 1 := by
        dsimp [t]; rw [hm1, one_div_mul_cancel (by positivity)]; norm_num
      dsimp [f]; rw [ht1, sub_self, zero_mul, one_div, hm1, one_div]
    have hdist_inv : dist ((0, 0) : ℝ × ℝ) (0, 1 / ((k : ℝ) + 1)) < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_zero, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)),
        max_eq_right (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
      exact hk
    refine ⟨m, by omega, s, by simp [s, h0ne, m], by simp [s], fun i ↦ ?_⟩
    have hi_ne : i.castSucc ≠ Fin.last m := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    by_cases hi_last : i.1 = k + 1
    · have hs_last : i.succ = Fin.last m := Fin.ext (by simp [Fin.val_succ, hi_last, m])
      have hc_eq : s i.castSucc = ((k + 1 : ℝ), 1 / ((k : ℝ) + 1)) := by simp [s, hi_ne, hi_last]
      rw [hc_eq, hs_last, show s (Fin.last m) = (0, 0) by simp [s], htop]; rwa [dist_comm]
    · have hs_ne : i.succ ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_last] at this
        have := i.2; omega
      by_cases hi_jump : i.1 = k
      · have hc_eq : s i.castSucc = ((k : ℝ), 0) :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne).trans
            ((ite_eq_right_iff.mpr fun h ↦ absurd h hi_last).trans (by simp [hi_jump]))
        have hs_eq : s i.succ = ((k + 1 : ℝ), 1 / ((k : ℝ) + 1)) :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne).trans
            (ite_eq_left_iff.mpr fun h ↦ absurd (by simp [Fin.val_succ, hi_jump]) h)
        rw [hc_eq, hs_eq, hray (k : ℝ) (Nat.cast_nonneg k)]
        simpa [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero] using hdist_inv
      · have hi_lt : i.1 < k := by have := i.2; omega
        have hc_eq : s i.castSucc = ((i.1 : ℝ), 0) :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne).trans
            (ite_eq_right_iff.mpr fun h ↦ absurd h hi_last)
        have hs_eq : s i.succ = (((i.1 + 1 : ℕ) : ℝ), 0) :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne).trans
            (ite_eq_right_iff.mpr fun h ↦ by simp only [Fin.val_succ] at h; omega)
        rw [hc_eq, hs_eq, hray (i.1 : ℝ) (Nat.cast_nonneg i.1)]
        push_cast; rw [dist_self]; exact hε
  · rintro ⟨p, _, hp⟩
    have h1 : (1 - t p) * (max 0 p.1 + 1) = 0 := congrArg Prod.fst hp
    have ht_zero : t p = 0 :=
      (div_eq_zero_iff.mp (congrArg Prod.snd hp)).resolve_right (hm_pos p.1).ne'
    rw [ht_zero, sub_zero, one_mul] at h1; linarith [le_max_left (0 : ℝ) p.1]

end Witnesses

end PaperLib.Dynamics
