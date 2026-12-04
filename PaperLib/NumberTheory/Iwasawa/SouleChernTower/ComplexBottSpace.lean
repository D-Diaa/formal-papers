/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott
public import TauCeti.Topology.Grassmannian.Orthonormal
public import TauCeti.Topology.Grassmannian.Stabilization
public import TauCeti.Topology.Homotopy.MappingPath.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Exact
public import TauCeti.Topology.Homotopy.MappingPath.Fiber

import PaperLib.NumberTheory.Iwasawa.SouleChernTower.FinitePlusLoc
import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization
import TauCeti.Topology.Grassmannian.Graph
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.SerreFibration.Exact

/-!
# True Infinite Unitary Group `U(∞)`, True Classifying Space `BU`, and Adams Fibers

Constructs the sequential colimits of closed embeddings realizing the infinite unitary group
$U(\infty) = \varinjlim_n U(n)$ and the true topological classifying space
$BU = \varinjlim_n \mathrm{Gr}_n(\mathbb{C}^{2n})$ in `TopCat.{0}` (with ZERO generalized
Eilenberg–MacLane substitution), proves unconditional topological complex Bott periodicity on both
`U(∞)` and true `BU`, and establishes the true mapping-path Adams fiber homotopy-group theorem on
`BU`:

## Main definitions

* `ComplexBottSpace.SeqColimit`, `ComplexBottSpace.seqIncl`, `ComplexBottSpace.complexU`,
  `ComplexBottSpace.complexBU`:
  sequential colimits along closed embeddings of $T_1$ spaces, $U(\infty)$, and true $BU$.
* `ComplexBottSpace.grassmannProj`, `ComplexBottSpace.buStep`:
  principal $U(n)$-bundle $V_n(\mathbb{C}^{n+q}) \to \mathrm{Gr}_n(\mathbb{C}^{n+q})$ and
  stabilization $\mathrm{Gr}_n(\mathbb{C}^{2n}) \hookrightarrow
  \mathrm{Gr}_{n+1}(\mathbb{C}^{2n+2})$.

## Main results

* `ComplexBottSpace.exists_subset_range_seqIncl_of_isCompact`,
  `ComplexBottSpace.bijective_homotopyGroup_seqIncl`:
  compact factoring and homotopy stability for sequential colimits of closed embeddings.
* `ComplexBottSpace.subsingleton_homotopyGroup_even_complexU`,
  `ComplexBottSpace.homotopyGroupOddComplexUEquivInt`,
  `ComplexBottSpace.subsingleton_homotopyGroup_odd_complexBU`,
  `ComplexBottSpace.homotopyGroupEvenComplexBUEquivInt`:
  unconditional Bott periodicity on $U(\infty)$ and true $BU$.
* `ComplexBottSpace.complexBU_adams_fiber_structure`:
  for any pointed endomorphism $\varphi : BU \to BU$ acting as $q^{m+1} - 1$ on
  $\pi_{2m+2}(BU) \simeq \mathbb{Z}$ ($q \ge 2$), $\mathrm{hofib}(\varphi)$ satisfies
  $\pi_{2m} = 0$ and $\pi_{2m-1} \simeq \mathbb{Z}/(q^m - 1)$ for all $m \ge 1$.

## References

* R. Bott, *The stable homotopy of the classical groups*, Ann. of Math. (2) **70** (1959), 313–337,
  doi:10.2307/1970106.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 978-0-521-79540-1,
  §4.2 and Appendix A.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton University Press, 1974, ISBN 978-0-691-08122-9, §5.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, doi:10.2307/1970825.
-/

public noncomputable section

open CategoryTheory Matrix Metric Set Topology TauCeti
open TauCeti.finiteOrthonormalFrame TauCeti.finiteGrassmannian
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott
open scoped Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace

/-! ### 1. Sequential Colimits of Closed Embeddings and True `U(∞)` -/

section SequentialColimit

variable {X : ℕ → Type} (f : ∀ n, X n → X (n + 1))

/-- Iterated transition map `X m → X n` along a sequence `f` for `m ≤ n`
(`\label{def:sct-cbs-seqcolim}`). -/
def seqTrans : ∀ {m n : ℕ}, m ≤ n → X m → X n
  | _, 0, h, x => (Nat.le_zero.mp h) ▸ x
  | m, n + 1, h, x =>
    if hmn : m = n + 1 then hmn ▸ x
    else f n (seqTrans (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)) x)

/-- Reflexivity of `seqTrans` (`\label{def:sct-cbs-seqcolim}`). -/
@[simp] theorem seqTrans_refl (n : ℕ) (x : X n) : seqTrans f (le_refl n) x = x := by
  cases n with
  | zero => rfl
  | succ n => simp [seqTrans]

/-- One-step recursion for `seqTrans` (`\label{def:sct-cbs-seqcolim}`). -/
theorem seqTrans_succ {m n : ℕ} (h : m ≤ n) (x : X m) :
    seqTrans f (Nat.le_succ_of_le h) x = f n (seqTrans f h x) := by
  have hne : m ≠ n + 1 := by omega
  simp [seqTrans, hne]

private lemma seqTrans_trans {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) (x : X m) :
    seqTrans f h₂ (seqTrans f h₁ x) = seqTrans f (h₁.trans h₂) x := by
  induction k with
  | zero => obtain rfl : n = 0 := Nat.le_zero.mp h₂; obtain rfl : m = 0 := Nat.le_zero.mp h₁; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk; rw [seqTrans_refl]
    · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hnk)
      rw [seqTrans_succ f hle, seqTrans_succ f (h₁.trans hle), ih hle]

private def seqColimitSetoid : Setoid (Σ n, X n) where
  r a b := ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), seqTrans f ha a.2 = seqTrans f hb b.2
  iseqv :=
    { refl := fun a ↦ ⟨a.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨k, ha, hb, h⟩ ↦ ⟨k, hb, ha, h.symm⟩
      trans := fun {a b c} ⟨k₁, ha₁, hb₁, h₁⟩ ⟨k₂, hb₂, hc₂, h₂⟩ ↦ by
        let K := max k₁ k₂
        refine ⟨K, ha₁.trans (le_max_left _ _), hc₂.trans (le_max_right _ _), ?_⟩
        rw [← seqTrans_trans f ha₁ (le_max_left k₁ k₂), h₁,
          seqTrans_trans f hb₁ (le_max_left k₁ k₂),
          ← seqTrans_trans f hb₂ (le_max_right k₁ k₂), h₂,
          seqTrans_trans f hc₂ (le_max_right k₁ k₂)] }

/-- Sequential colimit `colim_n X n` along `f` (`\label{def:sct-cbs-seqcolim}`). -/
def SeqColimit : Type := Quotient (seqColimitSetoid f)

/-- Canonical stage inclusion `X n → SeqColimit f` (`\label{def:sct-cbs-seqcolim}`). -/
def seqIncl (n : ℕ) (x : X n) : SeqColimit f := Quotient.mk (seqColimitSetoid f) ⟨n, x⟩

/-- Stage inclusion commutes with transition maps (`\label{def:sct-cbs-seqcolim}`). -/
@[simp] theorem seqIncl_seqTrans {m n : ℕ} (h : m ≤ n) (x : X m) :
    seqIncl f n (seqTrans f h x) = seqIncl f m x :=
  Quotient.sound ⟨n, le_refl n, h, seqTrans_refl f n _⟩

/-- One-step compatibility of `seqIncl` (`\label{def:sct-cbs-seqcolim}`). -/
@[simp] theorem seqIncl_step (n : ℕ) (x : X n) : seqIncl f (n + 1) (f n x) = seqIncl f n x := by
  simpa [seqTrans_succ f (le_refl n), seqTrans_refl] using seqIncl_seqTrans f (Nat.le_succ n) x

variable [∀ n, TopologicalSpace (X n)]

private lemma continuous_seqTrans (hf : ∀ n, Continuous (f n)) {m n : ℕ} (h : m ≤ n) :
    Continuous (seqTrans f h) := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; exact continuous_id
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; rw [show seqTrans f h = id from funext (seqTrans_refl f _)]; exact continuous_id
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)
      rw [show seqTrans f h = f n ∘ seqTrans f hle from funext (seqTrans_succ f hle)]
      exact (hf n).comp (ih hle)

private lemma isClosedEmbedding_seqTrans (hf : ∀ n, IsClosedEmbedding (f n)) {m n : ℕ} (h : m ≤ n) :
    IsClosedEmbedding (seqTrans f h) := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; exact IsClosedEmbedding.id
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn
      rw [show seqTrans f h = id from funext (seqTrans_refl f _)]; exact IsClosedEmbedding.id
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)
      rw [show seqTrans f h = f n ∘ seqTrans f hle from funext (seqTrans_succ f hle)]
      exact (hf n).comp (ih hle)

/-- Final topology on `SeqColimit f` (`\label{def:sct-cbs-seqcolim}`). -/
instance instTopologicalSpaceSeqColimit : TopologicalSpace (SeqColimit f) :=
  ⨆ n, TopologicalSpace.coinduced (seqIncl f n) inferInstance

/-- Continuity of stage inclusions `seqIncl f n` (`\label{def:sct-cbs-seqcolim}`). -/
@[fun_prop] theorem continuous_seqIncl (n : ℕ) : Continuous (seqIncl f n) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun m ↦ TopologicalSpace.coinduced (seqIncl f m) _) n)

private lemma isClosed_seqColimit_iff {C : Set (SeqColimit f)} :
    IsClosed C ↔ ∀ n, IsClosed (seqIncl f n ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iSup_iff, isOpen_coinduced, preimage_compl]

omit [∀ n, TopologicalSpace (X n)] in
private lemma seqIncl_injective (hf : ∀ n, Function.Injective (f n)) (n : ℕ) :
    Function.Injective (seqIncl f n) := fun x y hxy ↦ by
  obtain ⟨k, h1, h2, hk⟩ := Quotient.exact hxy
  have hInj : ∀ {m r : ℕ} (h : m ≤ r), Function.Injective (seqTrans f h) := by
    intro m r h; induction r with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; exact Function.injective_id
    | succ r ih =>
      by_cases hm : m = r + 1
      · subst hm
        have heq : seqTrans f h = id := funext (seqTrans_refl f (r + 1))
        rw [heq]; exact Function.injective_id
      · have hle : m ≤ r := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
        intro a b hab
        rw [seqTrans_succ f hle, seqTrans_succ f hle] at hab
        exact ih hle (hf r hab)
  exact hInj h1 hk

omit [∀ n, TopologicalSpace (X n)] in
private lemma seqIncl_eq_iff (hf : ∀ n, Function.Injective (f n)) {m n : ℕ} (h : m ≤ n)
    {x : X m} {y : X n} : seqIncl f m x = seqIncl f n y ↔ seqTrans f h x = y := by
  rw [← seqIncl_seqTrans f h x]
  exact (seqIncl_injective f hf n).eq_iff

private lemma isClosedEmbedding_seqIncl (hf : ∀ n, IsClosedEmbedding (f n)) (n : ℕ) :
    IsClosedEmbedding (seqIncl f n) := by
  have hInj : ∀ m, Function.Injective (f m) := fun m ↦ (hf m).injective
  refine .of_continuous_injective_isClosedMap (continuous_seqIncl f n)
    (seqIncl_injective f hInj n) fun C hC ↦ ?_
  rw [isClosed_seqColimit_iff]
  intro m
  rcases le_total m n with h | h
  · convert hC.preimage (continuous_seqTrans f (fun k ↦ (hf k).continuous) h) using 1
    ext x; simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [(seqIncl_eq_iff f hInj h).mp hxy.symm]; exact hy
    · intro hx; exact ⟨seqTrans f h x, hx, seqIncl_seqTrans f h x⟩
  · convert (isClosedEmbedding_seqTrans f hf h).isClosedMap C hC using 1
    ext y; simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, (seqIncl_eq_iff f hInj h).mp hxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (seqIncl_seqTrans f h x).symm⟩

/-- **Compact Factoring Lemma**: every compact subset of a sequential colimit of closed
embeddings of $T_1$ spaces lies in a finite stage (`\label{thm:sct-cbs-seqcolim}`). -/
theorem exists_subset_range_seqIncl_of_isCompact
    [∀ n, T1Space (X n)] (hf : ∀ n, IsClosedEmbedding (f n))
    {K : Set (SeqColimit f)} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ range (seqIncl f N) := by
  by_contra hNot
  push Not at hNot
  have hStep : ∀ n : ℕ, ∃ z ∈ K, z ∉ range (seqIncl f n) := fun n ↦ by
    obtain ⟨z, hzK, hzn⟩ := Set.not_subset.mp (hNot n); exact ⟨z, hzK, hzn⟩
  have hStage : ∀ z : SeqColimit f, ∃ m : ℕ, z ∈ range (seqIncl f m) := fun z ↦
    Quotient.inductionOn z fun ⟨m, x⟩ ↦ ⟨m, x, rfl⟩
  let seq : ℕ → ℕ × SeqColimit f := Nat.rec
    (let z₀ := (hStep 0).choose
     ((hStage z₀).choose, z₀))
    (fun _ prev ↦
      let z := (hStep (prev.1 + 1)).choose
      (max (prev.1 + 1) (hStage z).choose, z))
  have hMemK : ∀ k, (seq k).2 ∈ K := fun k ↦ by
    cases k with
    | zero => exact (hStep 0).choose_spec.1
    | succ k => exact (hStep ((seq k).1 + 1)).choose_spec.1
  have hIn : ∀ k, (seq k).2 ∈ range (seqIncl f (seq k).1) := fun k ↦ by
    cases k with
    | zero => exact (hStage _).choose_spec
    | succ k =>
      obtain ⟨x, hx⟩ := (hStage _).choose_spec
      exact ⟨seqTrans f (le_max_right _ _) x, (seqIncl_seqTrans f _ x).trans hx⟩
  have hNotIn : ∀ k, (seq (k + 1)).2 ∉ range (seqIncl f ((seq k).1 + 1)) := fun k ↦
    (hStep ((seq k).1 + 1)).choose_spec.2
  have hMono : StrictMono (fun k ↦ (seq k).1) := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hNotLe : ∀ {j k : ℕ}, j < k → (seq k).2 ∉ range (seqIncl f (seq j).1) := by
    intro j k hjk hmem
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hle : (seq j).1 ≤ (seq k').1 + 1 := by
      have : (seq j).1 ≤ (seq k').1 := hMono.monotone (by omega)
      omega
    obtain ⟨x, hx⟩ := hmem
    exact hNotIn k' ⟨seqTrans f hle x, (seqIncl_seqTrans f hle x).trans hx⟩
  have hInjSeq : Function.Injective (fun k ↦ (seq k).2) := fun i j hij ↦ by
    dsimp only at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hNotLe hlt (show (seq j).2 ∈ range (seqIncl f (seq i).1) by
        rw [← hij]; exact hIn i)).elim
    · rfl
    · exact (hNotLe hgt (show (seq i).2 ∈ range (seqIncl f (seq j).1) by
        rw [hij]; exact hIn j)).elim
  have hClosedSub : ∀ S : Set (SeqColimit f), S ⊆ range (fun k ↦ (seq k).2) → IsClosed S := by
    intro S hS
    rw [isClosed_seqColimit_iff]
    intro m
    have hFin : (seqIncl f m ⁻¹' S).Finite := by
      have hSub : seqIncl f m ⁻¹' S ⊆
          (seqIncl f m) ⁻¹' ((fun k ↦ (seq k).2) '' (Set.Iio (m + 1))) := by
        intro x hx
        obtain ⟨k, hk⟩ := hS hx
        have hklt : k < m + 1 := by
          by_contra hge
          have hle : m ≤ (seq m).1 := hMono.id_le m
          have hkm : m < k := by omega
          exact hNotLe hkm ⟨seqTrans f hle x, (seqIncl_seqTrans f hle x).trans hk.symm⟩
        exact ⟨k, hklt, hk⟩
      have hInjM := seqIncl_injective f (fun n ↦ (hf n).injective) m
      exact (((Set.finite_Iio (m + 1)).image (fun k ↦ (seq k).2)).preimage hInjM.injOn).subset hSub
    exact hFin.isClosed
  let T : Set (SeqColimit f) := range (fun k ↦ (seq k).2)
  have hTK : T ⊆ K := by rintro _ ⟨k, rfl⟩; exact hMemK k
  have hTComp : IsCompact T := hK.of_isClosed_subset (hClosedSub T Subset.rfl) hTK
  let U : ℕ → Set (SeqColimit f) := fun k ↦ (T \ {(seq k).2})ᶜ
  have hUOpen : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_compl_iff.mpr (hClosedSub _ Set.sdiff_subset)
  have hCov : T ⊆ ⋃ k, U k := by
    rintro _ ⟨k, rfl⟩
    exact mem_iUnion.mpr ⟨k, fun h ↦ h.2 rfl⟩
  obtain ⟨F, hFCov⟩ := hTComp.elim_finite_subcover U hUOpen hCov
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ ∉ F := ⟨F.sup id + 1, fun hmem ↦ by
    have hle := Finset.le_sup (f := id) hmem; simp only [id_eq] at hle; omega⟩
  have hInCov : (seq k₀).2 ∈ ⋃ k ∈ F, U k := hFCov ⟨k₀, rfl⟩
  simp only [mem_iUnion] at hInCov
  obtain ⟨k, hkF, hNotDiff⟩ := hInCov
  exact hNotDiff ⟨⟨k₀, rfl⟩, fun hEq ↦ hk₀ (hInjSeq hEq ▸ hkF)⟩

/-- Continuous maps from compact spaces into `SeqColimit f` factor continuously through a finite
stage (`\label{thm:sct-cbs-seqcolim}`). -/
theorem exists_factor_seqIncl_of_compact [∀ n, T1Space (X n)]
    (hf : ∀ n, IsClosedEmbedding (f n)) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, SeqColimit f)) :
    ∃ (N : ℕ) (gN : C(K, X N)),
      (⟨seqIncl f N, continuous_seqIncl f N⟩ : C(X N, SeqColimit f)).comp gN = g := by
  obtain ⟨N, hN⟩ :=
    exists_subset_range_seqIncl_of_isCompact f hf (isCompact_univ.image g.continuous)
  have hMem : ∀ x : K, ∃ y : X N, seqIncl f N y = g x := fun x ↦ hN ⟨x, mem_univ x, rfl⟩
  choose gN hgN using hMem
  have hCont : Continuous gN :=
    (isClosedEmbedding_seqIncl f hf N).isEmbedding.continuous_iff.mpr
      (by simpa only [Function.comp_def, hgN] using g.continuous)
  exact ⟨N, ⟨gN, hCont⟩, ContinuousMap.ext hgN⟩

/-- **Homotopy Stability of Sequential Colimits**: if `f n` is bijective on `π_k` for all `n ≥ N₀`
(at basepoints `b n` with `f n (b n) = b (n + 1)`), then `seqIncl f N₀` induces a bijection on
`π_k` (`\label{thm:sct-cbs-seqcolim}`). -/
theorem bijective_homotopyGroup_seqIncl [∀ n, T1Space (X n)]
    (hf : ∀ n, IsClosedEmbedding (f n)) (b : ∀ n, X n) (hb : ∀ n, f n (b n) = b (n + 1))
    {k N₀ : ℕ}
    (hBij : ∀ n, N₀ ≤ n →
      Function.Bijective (HomotopyGroup.map (N := Fin k) ⟨f n, (hf n).continuous⟩ (hb n))) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin k) ⟨seqIncl f N₀, continuous_seqIncl f N₀⟩
        (rfl : seqIncl f N₀ (b N₀) = seqIncl f N₀ (b N₀))) := by
  have hTransB : ∀ {m n : ℕ} (h : m ≤ n), seqTrans f h (b m) = b n := by
    intro m n h; induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; rfl
    | succ n ih =>
      by_cases hm : m = n + 1
      · subst hm; exact seqTrans_refl f (n + 1) _
      · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
        rw [seqTrans_succ f hle, ih hle, hb n]
  have hIdBij : ∀ r : ℕ,
      Function.Bijective (HomotopyGroup.map (N := Fin k) (ContinuousMap.id (X r))
        (rfl : ContinuousMap.id (X r) (b r) = b r)) := fun r ↦ by
    have hEq : HomotopyGroup.map (N := Fin k) (ContinuousMap.id (X r))
        (rfl : ContinuousMap.id (X r) (b r) = b r) = id :=
      funext HomotopyGroup.map_id_apply
    rw [hEq]; exact Function.bijective_id
  have hTransBij : ∀ {m n : ℕ} (hN : N₀ ≤ m) (h : m ≤ n),
      Function.Bijective (HomotopyGroup.map (N := Fin k)
        ⟨seqTrans f h, continuous_seqTrans f (fun r ↦ (hf r).continuous) h⟩ (hTransB h)) := by
    intro m n hN h; induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp h
      have heq : (⟨seqTrans f (le_refl 0), continuous_seqTrans f (fun r ↦ (hf r).continuous)
          (le_refl 0)⟩ : C(X 0, X 0)) = ContinuousMap.id _ :=
        ContinuousMap.ext (seqTrans_refl f 0)
      exact (HomotopyGroup.bijective_map_congr heq (hTransB (le_refl 0)) rfl).mpr (hIdBij 0)
    | succ n ih =>
      by_cases hm : m = n + 1
      · subst hm
        have heq : (⟨seqTrans f (le_refl (n + 1)),
            continuous_seqTrans f (fun r ↦ (hf r).continuous) (le_refl (n + 1))⟩ :
            C(X (n + 1), X (n + 1))) = ContinuousMap.id _ :=
          ContinuousMap.ext (seqTrans_refl f (n + 1))
        exact (HomotopyGroup.bijective_map_congr heq (hTransB (le_refl (n + 1))) rfl).mpr
          (hIdBij (n + 1))
      · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
        have hcomp : (⟨seqTrans f h, continuous_seqTrans f (fun r ↦ (hf r).continuous) h⟩ :
            C(X m, X (n + 1))) =
            (⟨f n, (hf n).continuous⟩ : C(X n, X (n + 1))).comp
              ⟨seqTrans f hle, continuous_seqTrans f (fun r ↦ (hf r).continuous) hle⟩ :=
          ContinuousMap.ext fun x ↦ seqTrans_succ f hle x
        refine (HomotopyGroup.bijective_map_congr hcomp (hTransB h)
          (by change f n (seqTrans f hle (b m)) = b (n + 1); rw [hTransB hle, hb n])).mpr ?_
        have hEqComp : HomotopyGroup.map (N := Fin k)
              ((⟨f n, (hf n).continuous⟩ : C(X n, X (n + 1))).comp
                ⟨seqTrans f hle, continuous_seqTrans f (fun r ↦ (hf r).continuous) hle⟩)
              (by change f n (seqTrans f hle (b m)) = b (n + 1); rw [hTransB hle, hb n]) =
            HomotopyGroup.map (N := Fin k) (⟨f n, (hf n).continuous⟩ : C(X n, X (n + 1))) (hb n) ∘
              HomotopyGroup.map (N := Fin k) ⟨seqTrans f hle,
                continuous_seqTrans f (fun r ↦ (hf r).continuous) hle⟩ (hTransB hle) :=
          funext fun a ↦ (HomotopyGroup.map_comp_apply _ _ _ _ a).symm
        rw [hEqComp]
        exact (hBij n (hN.trans hle)).comp (ih hle)
  have hInjIncl := seqIncl_injective f (fun r ↦ (hf r).injective)
  constructor
  · intro a₁ a₂ hEq
    obtain ⟨F₁, rfl⟩ := Quotient.exists_rep a₁
    obtain ⟨F₂, rfl⟩ := Quotient.exists_rep a₂
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at hEq
    obtain ⟨H⟩ := Quotient.exact hEq
    obtain ⟨N, HN, hHN⟩ := exists_factor_seqIncl_of_compact f hf H.toContinuousMap
    let M := max N₀ N
    have hM1 : N₀ ≤ M := le_max_left N₀ N
    have hM2 : N ≤ M := le_max_right N₀ N
    let gM1 : C(X N₀, X M) :=
      ⟨seqTrans f hM1, continuous_seqTrans f (fun r ↦ (hf r).continuous) hM1⟩
    let HM : C(I × I^(Fin k), X M) :=
      (⟨seqTrans f hM2, continuous_seqTrans f (fun r ↦ (hf r).continuous) hM2⟩ :
        C(X N, X M)).comp HN
    have hHM_incl : ∀ p, seqIncl f M (HM p) = H p := fun p ↦
      (seqIncl_seqTrans f hM2 (HN p)).trans (ContinuousMap.congr_fun hHN p)
    have hMapEq (F : Ω^ (Fin k) (X N₀) (b N₀)) (y : I^(Fin k)) :
        (GenLoop.map ⟨seqIncl f N₀, continuous_seqIncl f N₀⟩ rfl F) y =
          seqIncl f M ((GenLoop.map gM1 (hTransB hM1) F) y) := by
      rw [GenLoop.map_apply, GenLoop.map_apply]
      exact (seqIncl_seqTrans f hM1 (F y)).symm
    have hRel : GenLoop.Homotopic (GenLoop.map gM1 (hTransB hM1) F₁)
        (GenLoop.map gM1 (hTransB hM1) F₂) :=
      ⟨{ toFun := HM, continuous_toFun := HM.continuous
         map_zero_left := fun y ↦ hInjIncl M <|
           (hHM_incl (0, y)).trans <| (H.apply_zero y).trans (hMapEq F₁ y)
         map_one_left := fun y ↦ hInjIncl M <|
           (hHM_incl (1, y)).trans <| (H.apply_one y).trans (hMapEq F₂ y)
         prop' := fun t y hy ↦ hInjIncl M <|
           (hHM_incl (t, y)).trans <| (H.prop' t y hy).trans (hMapEq F₁ y) }⟩
    exact (hTransBij (le_refl N₀) hM1).1 (by
      rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]; exact Quotient.sound hRel)
  · intro c
    obtain ⟨G, rfl⟩ := Quotient.exists_rep c
    obtain ⟨N, GN, hGN⟩ := exists_factor_seqIncl_of_compact f hf G.1
    let M := max N₀ N
    have hM1 : N₀ ≤ M := le_max_left N₀ N
    have hM2 : N ≤ M := le_max_right N₀ N
    let gM1 : C(X N₀, X M) :=
      ⟨seqTrans f hM1, continuous_seqTrans f (fun r ↦ (hf r).continuous) hM1⟩
    let GM_raw : C(I^(Fin k), X M) :=
      (⟨seqTrans f hM2, continuous_seqTrans f (fun r ↦ (hf r).continuous) hM2⟩ :
        C(X N, X M)).comp GN
    have hGM_incl : ∀ y, seqIncl f M (GM_raw y) = G y := fun y ↦
      (seqIncl_seqTrans f hM2 (GN y)).trans (ContinuousMap.congr_fun hGN y)
    let GM : Ω^ (Fin k) (X M) (b M) := ⟨GM_raw, fun y hy ↦ hInjIncl M <|
      (hGM_incl y).trans <| (GenLoop.boundary G y hy).trans <|
        (seqIncl_seqTrans f hM1 (b N₀)).symm.trans (congrArg (seqIncl f M) (hTransB hM1))⟩
    obtain ⟨a, ha⟩ := (hTransBij (le_refl N₀) hM1).2 ⟦GM⟧
    obtain ⟨F, rfl⟩ := Quotient.exists_rep a
    refine ⟨⟦F⟧, ?_⟩
    rw [HomotopyGroup.map_mk] at ha ⊢
    obtain ⟨H⟩ := Quotient.exact ha
    have hMapEq (y : I^(Fin k)) :
        seqIncl f M ((GenLoop.map gM1 (hTransB hM1) F) y) =
          (GenLoop.map ⟨seqIncl f N₀, continuous_seqIncl f N₀⟩ rfl F) y := by
      rw [GenLoop.map_apply, GenLoop.map_apply]
      exact seqIncl_seqTrans f hM1 (F y)
    refine Quotient.sound ⟨{
      toFun := fun p ↦ seqIncl f M (H p)
      continuous_toFun := (continuous_seqIncl f M).comp H.continuous
      map_zero_left := fun y ↦ (congrArg (seqIncl f M) (H.apply_zero y)).trans (hMapEq y)
      map_one_left := fun y ↦ (congrArg (seqIncl f M) (H.apply_one y)).trans (hGM_incl y)
      prop' := fun t y hy ↦ (congrArg (seqIncl f M) (H.prop' t y hy)).trans (hMapEq y) }⟩

/-- One-step unitary stabilization $U(n) \hookrightarrow U(n+1)$
(`\label{def:sct-cbs-complexU}`). -/
@[expose] def unitaryStep (n : ℕ) : unitaryGroup (Fin n) ℂ → unitaryGroup (Fin (n + 1)) ℂ :=
  unitaryPadOne (Nat.le_succ n)

private lemma isClosedEmbedding_unitaryStep (n : ℕ) : IsClosedEmbedding (unitaryStep n) :=
  (continuous_unitaryPadOne (Nat.le_succ n)).isClosedEmbedding fun A B hAB ↦
    Subtype.ext <| Matrix.ext fun i j ↦ by
      have h := congrArg (fun M : unitaryGroup (Fin (n + 1)) ℂ ↦ M.1 i.castSucc j.castSucc) hAB
      simpa [unitaryStep, coe_unitaryPadOne_apply, i.isLt, j.isLt] using h

/-- The infinite unitary group $U(\infty) = \varinjlim_n U(n)$ as a `TopCat.{0}` object
(`\label{def:sct-cbs-complexU}`). -/
@[expose] def complexU : TopCat.{0} := TopCat.of (SeqColimit unitaryStep)

/-- Canonical basepoint $1 \in U(\infty)$ (`\label{def:sct-cbs-complexU}`). -/
@[expose] def complexUBase : complexU := seqIncl unitaryStep 0 1

/-- Canonical stage inclusion $U(n) \hookrightarrow U(\infty)$ (`\label{def:sct-cbs-complexU}`). -/
def unitaryToComplexU (n : ℕ) : TopCat.of (unitaryGroup (Fin n) ℂ) ⟶ complexU :=
  TopCat.ofHom ⟨seqIncl unitaryStep n, continuous_seqIncl unitaryStep n⟩

/-- `unitaryToComplexU n` preserves the basepoint `1` (`\label{def:sct-cbs-complexU}`). -/
@[simp] theorem unitaryToComplexU_one (n : ℕ) : unitaryToComplexU n 1 = complexUBase := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change seqIncl unitaryStep (n + 1) 1 = complexUBase
    rw [← unitaryPadOne_one (Nat.le_succ n)]
    exact (seqIncl_step unitaryStep n 1).trans ih

/-- **Stable Homotopy Isomorphism** `π_k(U(n), 1) ≃ π_k(U(∞), 1)` for `k < 2 * n`
(`\label{thm:sct-cbs-complexU-bott}`). -/
theorem bijective_homotopyGroup_unitaryToComplexU {k n : ℕ} (hkn : k < 2 * n) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin k) (unitaryToComplexU n).hom (unitaryToComplexU_one n)) := by
  have h1 := bijective_homotopyGroup_seqIncl unitaryStep isClosedEmbedding_unitaryStep
    (fun m ↦ (1 : unitaryGroup (Fin m) ℂ)) (fun m ↦ unitaryPadOne_one (Nat.le_succ m))
    (k := k) (N₀ := n) fun m hnm ↦
      (HomotopyGroup.bijective_map_congr rfl rfl (unitaryPadOne_one (Nat.le_succ m))).mp
        ⟨(isNConnected_unitaryPadOne (Nat.le_succ m)).injective k (by omega) 1,
         (isNConnected_unitaryPadOne (Nat.le_succ m)).surjective k (by omega) 1⟩
  exact (HomotopyGroup.bijective_map_congr
    (f₁ := ⟨seqIncl unitaryStep n, continuous_seqIncl unitaryStep n⟩)
    (f₂ := (unitaryToComplexU n).hom) rfl rfl (unitaryToComplexU_one n)).mp h1

/-- **Unconditional Complex Bott Periodicity on $U(\infty)$ (Even Vanishing)**:
`Subsingleton (π_{2 * m} complexU complexUBase)` for all `m : ℕ`
(`\label{thm:sct-cbs-complexU-bott}`). -/
theorem subsingleton_homotopyGroup_even_complexU (m : ℕ) :
    Subsingleton (π_ (2 * m) complexU complexUBase) := by
  have _ := subsingleton_homotopyGroup_even_unitaryGroup (m := m) (n := m + 1) (Nat.lt_succ_self m)
  exact (bijective_homotopyGroup_unitaryToComplexU
    (k := 2 * m) (n := m + 1) (by omega)).2.subsingleton

/-- **Unconditional Complex Bott Periodicity on $U(\infty)$ (Odd $\mathbb{Z}$)**:
`Additive (π_{2 * m + 1} complexU complexUBase) ≃+ ℤ` for all `m : ℕ`
(`\label{thm:sct-cbs-complexU-bott}`). -/
def homotopyGroupOddComplexUEquivInt (m : ℕ) :
    Additive (π_ (2 * m + 1) complexU complexUBase) ≃+ ℤ :=
  let eStab : π_ (2 * m + 1) (unitaryGroup (Fin (m + 1)) ℂ) 1 ≃*
      π_ (2 * m + 1) complexU complexUBase :=
    MulEquiv.ofBijective
      (HomotopyGroup.mapHom (N := Fin (2 * m + 1)) (unitaryToComplexU (m + 1)).hom
        (unitaryToComplexU_one (m + 1)))
      (bijective_homotopyGroup_unitaryToComplexU (k := 2 * m + 1) (n := m + 1) (by omega))
  (MulEquiv.toAdditive eStab).symm.trans
    (homotopyGroupOddUnitaryEquivInt (m := m) (n := m + 1) (Nat.lt_succ_self m))

end SequentialColimit

/-! ### 2. Principal $U(n)$-Bundles, True `BU`, Bott Periodicity on `BU`, and Adams Fibers -/

section TrueComplexBU

/-- Principal $U(n)$-bundle projection $V_n(\mathbb{C}^{n+q}) \to \mathrm{Gr}_n(\mathbb{C}^{n+q})$
(`\label{def:sct-cbs-grassmann-bundle}`). -/
def grassmannProj (n q : ℕ) :
    finiteOrthonormalFrame ℂ n (n + q) → finiteGrassmannian ℂ n (n + q) :=
  fun f ↦ frameSpan f.toFullRankFrame

/-- Continuity of `grassmannProj n q` (`\label{def:sct-cbs-grassmann-bundle}`). -/
@[fun_prop] theorem continuous_grassmannProj (n q : ℕ) : Continuous (grassmannProj n q) :=
  continuous_frameSpan.comp continuous_toFullRankFrame

private def graphOrthoSection (n q : ℕ) (V : finiteGrassmannian ℂ n (n + q)) :
    finiteOrthonormalFrame ℂ n (n + q) :=
  (graphFrame (graphChart V)).orthonormalize

private lemma continuousOn_graphOrthoSection (n q : ℕ) :
    ContinuousOn (graphOrthoSection n q) (graphChart (𝕜 := ℂ) (r := n) (q := q)).source :=
  (finiteFullRankFrame.continuous_orthonormalize.comp continuous_graphFrame).comp_continuousOn
    graphChart.continuousOn

private lemma grassmannProj_graphOrthoSection {n q : ℕ} {V : finiteGrassmannian ℂ n (n + q)}
    (hV : V ∈ (graphChart (𝕜 := ℂ) (r := n) (q := q)).source) :
    grassmannProj n q (graphOrthoSection n q V) = V := by
  dsimp only [grassmannProj, graphOrthoSection]
  rw [frameSpan_toFullRankFrame_orthonormalize, frameSpan_graphFrame]
  have h1 := graphChart.left_inv hV
  simpa only [graphChart_symm_apply] using h1

private def changeOfFrameMatrix {n N : ℕ} (f g : finiteOrthonormalFrame ℂ n N) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ inner ℂ (WithLp.toLp 2 (g.1 j) : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 (f.1 i))

private lemma continuous_changeOfFrameMatrix {n N : ℕ} :
    Continuous (fun p : finiteOrthonormalFrame ℂ n N × finiteOrthonormalFrame ℂ n N ↦
      changeOfFrameMatrix p.1 p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Continuous.inner
      ((PiLp.continuous_toLp 2 _).comp ((continuous_apply j).comp
        (continuous_subtype_val.comp continuous_snd)))
      ((PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst)))

private lemma changeOfFrameMatrix_smul {n N : ℕ} (A : unitaryGroup (Fin n) ℂ)
    (f g : finiteOrthonormalFrame ℂ n N) :
    changeOfFrameMatrix (A • f) g = A.1 * changeOfFrameMatrix f g := by
  ext i j
  simp only [changeOfFrameMatrix, Matrix.mul_apply, finiteOrthonormalFrame.coe_smul,
    WithLp.toLp_sum, WithLp.toLp_smul, inner_sum, inner_smul_right]

private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {g : ι → X → ℂ} (hg : ∀ i, Continuous (g i)) : Continuous fun x ↦ ∑ i : ι, g i x := by
  classical
  have hS : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, g i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact continuous_add.comp ((hg a).prodMk ih)
  exact hS Finset.univ

private lemma continuous_unitary_smul_frame {n N : ℕ} :
    Continuous fun p : unitaryGroup (Fin n) ℂ × finiteOrthonormalFrame ℂ n N ↦ p.1 • p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun j ↦ continuous_pi fun k ↦ ?_) _
  have hF : Continuous fun p : unitaryGroup (Fin n) ℂ × finiteOrthonormalFrame ℂ n N ↦ p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hS : Continuous fun p : unitaryGroup (Fin n) ℂ × finiteOrthonormalFrame ℂ n N ↦ p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact continuous_sum_fin fun i ↦
    continuous_smul.comp
      (((continuous_apply i).comp ((continuous_apply j).comp hF)).prodMk
        ((continuous_apply k).comp ((continuous_apply i).comp hS)))

private lemma changeOfFrameMatrix_mem_unitary_of_same_span {n N : ℕ}
    {f g : finiteOrthonormalFrame ℂ n N}
    (h : frameSpan f.toFullRankFrame = frameSpan g.toFullRankFrame) :
    changeOfFrameMatrix f g ∈ unitaryGroup (Fin n) ℂ := by
  obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp h.symm
  have hId : changeOfFrameMatrix g g = 1 := Matrix.ext fun i j ↦ by
    change inner ℂ (WithLp.toLp 2 (g.1 j) : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 (g.1 i)) = _
    simp only [orthonormal_iff_ite.mp g.2 j i, Matrix.one_apply, eq_comm]
  rw [← hA, changeOfFrameMatrix_smul, hId, Matrix.mul_one]
  exact A.2

private def grassmannUnitaryMap {n N : ℕ} (A : unitaryGroup (Fin N) ℂ) :
    finiteGrassmannian ℂ n N → finiteGrassmannian ℂ n N :=
  fun V ↦ (unitaryOrbitHomeomorph ℂ n N)
    (Quotient.liftOn ((unitaryOrbitHomeomorph ℂ n N).symm V)
      (fun f ↦ Quotient.mk _ (unitaryMap A f))
      fun _ f₂ h ↦ Quotient.sound <| by
        obtain ⟨B, rfl⟩ := h
        exact ⟨B, (unitaryMap_smul A B f₂).symm⟩)

private lemma grassmannUnitaryMap_frameSpan {n N : ℕ} (A : unitaryGroup (Fin N) ℂ)
    (f : finiteOrthonormalFrame ℂ n N) :
    grassmannUnitaryMap A (frameSpan f.toFullRankFrame) =
      frameSpan (unitaryMap A f).toFullRankFrame := by
  simp [grassmannUnitaryMap]

private lemma continuous_grassmannUnitaryMap {n N : ℕ} (A : unitaryGroup (Fin N) ℂ) :
    Continuous (grassmannUnitaryMap (n := n) A) := by
  refine isQuotientMap_frameSpan_toFullRankFrame.continuous_iff.mpr ?_
  exact ((continuous_frameSpan.comp continuous_toFullRankFrame).comp
    (continuous_unitaryMap.comp (continuous_const.prodMk continuous_id))).congr
    fun f ↦ (grassmannUnitaryMap_frameSpan A f).symm

private lemma grassmannUnitaryMap_mul {n N : ℕ} (A B : unitaryGroup (Fin N) ℂ)
    (V : finiteGrassmannian ℂ n N) :
    grassmannUnitaryMap (A * B) V = grassmannUnitaryMap A (grassmannUnitaryMap B V) := by
  obtain ⟨f, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  rw [grassmannUnitaryMap_frameSpan, grassmannUnitaryMap_frameSpan, grassmannUnitaryMap_frameSpan,
    unitaryMap_mul]

private lemma grassmannUnitaryMap_one {n N : ℕ} (V : finiteGrassmannian ℂ n N) :
    grassmannUnitaryMap (1 : unitaryGroup (Fin N) ℂ) V = V := by
  obtain ⟨f, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  rw [grassmannUnitaryMap_frameSpan, unitaryMap_one]

/-- The principal $U(n)$-bundle `grassmannProj n q : V_n(ℂ^{n+q}) → Gr_n(ℂ^{n+q})` is locally
trivial with fibre $U(n)$, hence a Serre fibration (`\label{thm:sct-cbs-grassmann-bundle}`). -/
theorem grassmannProj_mem_serreFibrations (n q : ℕ) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨grassmannProj n q, continuous_grassmannProj n q⟩ :
        TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶
          TopCat.of (finiteGrassmannian ℂ n (n + q))) := by
  have _ : ContinuousSMul (unitaryGroup (Fin n) ℂ) (finiteOrthonormalFrame ℂ n (n + q)) :=
    ⟨continuous_unitary_smul_frame⟩
  let eOrb := unitaryOrbitHomeomorph ℂ n (n + q)
  have hOrbSerre : TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel (unitaryGroup (Fin n) ℂ)
        (finiteOrthonormalFrame ℂ n (n + q))), continuous_quot_mk⟩ :
        TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶ TopCat.of _) := by
    classical
    refine TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
      (F := unitaryGroup (Fin n) ℂ) fun z ↦ ?_
    let V := eOrb z
    obtain ⟨f₀, hf₀⟩ := frameSpan_toFullRankFrame_surjective V
    obtain ⟨A, hA⟩ := unitaryMap_standard_surjective (𝕜 := ℂ) (Nat.le_add_right n q) f₀
    let W0 : Set (finiteGrassmannian ℂ n (n + q)) := (graphChart (𝕜 := ℂ) (r := n) (q := q)).source
    let Wg : Set (finiteGrassmannian ℂ n (n + q)) := grassmannUnitaryMap A⁻¹ ⁻¹' W0
    let W : Set (MulAction.orbitRel.Quotient (unitaryGroup (Fin n) ℂ)
        (finiteOrthonormalFrame ℂ n (n + q))) := eOrb ⁻¹' Wg
    have hWopen : IsOpen W :=
      (graphChart.open_source.preimage (continuous_grassmannUnitaryMap A⁻¹)).preimage
        eOrb.continuous
    let s : finiteGrassmannian ℂ n (n + q) → finiteOrthonormalFrame ℂ n (n + q) :=
      fun U ↦ unitaryMap A (graphOrthoSection n q (grassmannUnitaryMap A⁻¹ U))
    have hs_proj : ∀ U ∈ Wg, grassmannProj n q (s U) = U := fun U hU ↦ by
      change frameSpan (unitaryMap A _).toFullRankFrame = U
      rw [← grassmannUnitaryMap_frameSpan]
      change grassmannUnitaryMap A (grassmannProj n q (graphOrthoSection n q
        (grassmannUnitaryMap A⁻¹ U))) = U
      rw [grassmannProj_graphOrthoSection hU, ← grassmannUnitaryMap_mul, mul_inv_cancel,
        grassmannUnitaryMap_one]
    have hs_cont : ContinuousOn s Wg :=
      (continuous_unitaryMap.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
        ((continuousOn_graphOrthoSection n q).comp
          (continuous_grassmannUnitaryMap A⁻¹).continuousOn fun _ h ↦ h)
    let uRaw : finiteOrthonormalFrame ℂ n (n + q) → Matrix (Fin n) (Fin n) ℂ :=
      fun f ↦ changeOfFrameMatrix f (s (grassmannProj n q f))
    let u : finiteOrthonormalFrame ℂ n (n + q) → unitaryGroup (Fin n) ℂ := fun f ↦
      if h : uRaw f ∈ unitaryGroup (Fin n) ℂ then ⟨uRaw f, h⟩ else 1
    have hu_mem : ∀ f ∈ Quotient.mk (MulAction.orbitRel _ _) ⁻¹' W,
        uRaw f ∈ unitaryGroup (Fin n) ℂ := fun f hf ↦ by
      have hfW : grassmannProj n q f ∈ Wg := by
        change frameSpan f.toFullRankFrame ∈ Wg
        rw [← unitaryOrbitHomeomorph_mk f]; exact hf
      exact changeOfFrameMatrix_mem_unitary_of_same_span (hs_proj _ hfW).symm
    have hu_cont : ContinuousOn u (Quotient.mk (MulAction.orbitRel _ _) ⁻¹' W) := by
      have hRawCont : ContinuousOn uRaw (Quotient.mk (MulAction.orbitRel _ _) ⁻¹' W) :=
        continuous_changeOfFrameMatrix.comp_continuousOn
          (continuousOn_id.prodMk (hs_cont.comp (continuous_grassmannProj n q).continuousOn
            fun f hf ↦ by
              change frameSpan f.toFullRankFrame ∈ Wg
              rw [← unitaryOrbitHomeomorph_mk f]; exact hf))
      have hVal : ContinuousOn (fun f ↦ (u f).1) (Quotient.mk (MulAction.orbitRel _ _) ⁻¹' W) :=
        hRawCont.congr fun f hf ↦ by simp [u, hu_mem f hf]
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuousOn_iff_continuous_domRestrict.mp hVal).subtype_mk _)
    have hu_smul : ∀ (B : unitaryGroup (Fin n) ℂ),
        ∀ f ∈ Quotient.mk (MulAction.orbitRel _ _) ⁻¹' W, u (B • f) = B * u f := fun B f hf ↦ by
      have hBf : B • f ∈ Quotient.mk (MulAction.orbitRel _ _) ⁻¹' W := by
        have hEq : Quotient.mk (MulAction.orbitRel (unitaryGroup (Fin n) ℂ) _) (B • f) =
            Quotient.mk _ f := Quotient.sound ⟨B, rfl⟩
        simpa [hEq] using hf
      refine Subtype.ext ?_
      simp only [u, hu_mem (B • f) hBf, hu_mem f hf, ↓reduceDIte, Submonoid.coe_mul]
      change changeOfFrameMatrix (B • f) (s (grassmannProj n q (B • f))) = _
      rw [show grassmannProj n q (B • f) = grassmannProj n q f from
        frameSpan_toFullRankFrame_smul B f, changeOfFrameMatrix_smul]
    refine ⟨orbitTrivialization W hWopen u hu_cont hu_smul, ?_⟩
    rw [orbitTrivialization_baseSet]
    change V ∈ Wg
    have hVeq : V = grassmannUnitaryMap A
        (frameSpan (standard ℂ (Nat.le_add_right n q)).toFullRankFrame) := by
      dsimp only at hA hf₀
      rw [grassmannUnitaryMap_frameSpan, hA, hf₀]
    rw [hVeq]
    change grassmannUnitaryMap A⁻¹ (grassmannUnitaryMap A _) ∈
      (graphChart (𝕜 := ℂ) (r := n) (q := q)).source
    rw [← grassmannUnitaryMap_mul, inv_mul_cancel, grassmannUnitaryMap_one, graphChart_source]
    refine ⟨0, ?_⟩
    rw [← frameSpan_graphFrame (0 : Matrix (Fin n) (Fin q) ℂ)]
    congr 1; apply Subtype.ext; funext i j
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · rw [graphFrame_castAdd, coe_toFullRankFrame, coe_standard]
      simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    · rw [graphFrame_natAdd, coe_toFullRankFrame, coe_standard]
      have hne : Fin.natAdd n j ≠ Fin.castLE (Nat.le_add_right n q) i := fun hEq ↦ by
        have := congrArg Fin.val hEq; simp at this; omega
      simp [hne]
  let eTop : TopCat.of (MulAction.orbitRel.Quotient (unitaryGroup (Fin n) ℂ)
      (finiteOrthonormalFrame ℂ n (n + q))) ≅ TopCat.of (finiteGrassmannian ℂ n (n + q)) :=
    TopCat.isoOfHomeo eOrb
  have hEq : (TopCat.ofHom ⟨grassmannProj n q, continuous_grassmannProj n q⟩ :
      TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶ TopCat.of (finiteGrassmannian ℂ n (n + q))) =
      TopCat.ofHom ⟨Quotient.mk _, continuous_quot_mk⟩ ≫ eTop.hom :=
    TopCat.hom_ext (ContinuousMap.ext fun f ↦ (unitaryOrbitHomeomorph_mk f).symm)
  rw [hEq]
  exact (TauCeti.TopCat.serreFibrations.cancel_right_of_respectsIso _ eTop.hom).mpr hOrbSerre

/-- Basepoint of `Gr_n(ℂ^{n+q})`: span of the standard `n`-frame (`\label{def:sct-cbs-bu}`). -/
def grassmannBase (n q : ℕ) : finiteGrassmannian ℂ n (n + q) :=
  grassmannProj n q (standard ℂ (Nat.le_add_right n q))

private def grassmannFiberHomeomorph (n q : ℕ) :
    unitaryGroup (Fin n) ℂ ≃ₜ
      (TopCat.ofHom ⟨grassmannProj n q, continuous_grassmannProj n q⟩ :
        TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶
          TopCat.of (finiteGrassmannian ℂ n (n + q))).fiber (grassmannBase n q) :=
  let s₀ := standard ℂ (Nat.le_add_right n q)
  have hId : changeOfFrameMatrix s₀ s₀ = 1 := Matrix.ext fun i j ↦ by
    change inner ℂ (WithLp.toLp 2 (s₀.1 j) : EuclideanSpace ℂ (Fin (n + q)))
      (WithLp.toLp 2 (s₀.1 i)) = _
    simp only [orthonormal_iff_ite.mp s₀.2 j i, Matrix.one_apply, eq_comm]
  { toFun := fun A ↦ ⟨A • s₀, Set.mem_singleton_iff.mpr (frameSpan_toFullRankFrame_smul A s₀)⟩
    invFun := fun f ↦ ⟨changeOfFrameMatrix f.1 s₀,
      changeOfFrameMatrix_mem_unitary_of_same_span (Set.mem_singleton_iff.mp f.2)⟩
    left_inv := fun A ↦ Subtype.ext <| by
      change changeOfFrameMatrix (A • s₀) s₀ = A.1
      rw [changeOfFrameMatrix_smul, hId, Matrix.mul_one]
    right_inv := fun f ↦ Subtype.ext <| by
      obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp (Set.mem_singleton_iff.mp f.2).symm
      have hEq : (⟨changeOfFrameMatrix f.1 s₀,
          changeOfFrameMatrix_mem_unitary_of_same_span (Set.mem_singleton_iff.mp f.2)⟩ :
          unitaryGroup (Fin n) ℂ) = A := Subtype.ext <| by
        change changeOfFrameMatrix f.1 s₀ = A.1
        rw [← hA, changeOfFrameMatrix_smul, hId, Matrix.mul_one]
      change (⟨changeOfFrameMatrix f.1 s₀,
        changeOfFrameMatrix_mem_unitary_of_same_span (Set.mem_singleton_iff.mp f.2)⟩ :
        unitaryGroup (Fin n) ℂ) • s₀ = f.1
      dsimp only at hA; rw [hEq, hA]
    continuous_toFun := Continuous.subtype_mk
      (continuous_unitary_smul_frame.comp (continuous_id.prodMk continuous_const)) _
    continuous_invFun := Continuous.subtype_mk
      (continuous_changeOfFrameMatrix.comp (continuous_subtype_val.prodMk continuous_const)) _ }

private lemma grassmannFiberHomeomorph_one (n q : ℕ) :
    grassmannFiberHomeomorph n q 1 = ⟨standard ℂ (Nat.le_add_right n q), rfl⟩ :=
  Subtype.ext (one_smul _ _)

/-- **Fibration Boundary Isomorphism on Complex Grassmannians**:
`π_{k+1}(Gr_n(ℂ^{n+q})) ≃* π_k(U(n))` for `1 ≤ k` and `k < 2 * q`
(`\label{thm:sct-cbs-grassmann-pi}`). -/
def grassmannPiMulEquivUnitary {n q k : ℕ} (hk : k + 1 < 2 * q) :
    π_ (k + 2) (finiteGrassmannian ℂ n (n + q)) (grassmannBase n q) ≃*
      π_ (k + 1) (unitaryGroup (Fin n) ℂ) 1 := by
  let p : TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶
      TopCat.of (finiteGrassmannian ℂ n (n + q)) :=
    TopCat.ofHom ⟨grassmannProj n q, continuous_grassmannProj n q⟩
  let e₀ : p.fiber (grassmannBase n q) := ⟨standard ℂ (Nat.le_add_right n q), rfl⟩
  have hp := grassmannProj_mem_serreFibrations n q
  have _ : Subsingleton (HomotopyGroup (Option (Fin (k + 1)))
      (finiteOrthonormalFrame ℂ n (n + q)) e₀.1) :=
    subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right n q) e₀.1
  have _ : Subsingleton (HomotopyGroup (Fin (k + 1))
      (finiteOrthonormalFrame ℂ n (n + q)) e₀.1) :=
    subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right n q) e₀.1
  let eBdy : HomotopyGroup (Option (Fin (k + 1))) (finiteGrassmannian ℂ n (n + q))
        (grassmannBase n q) ≃*
      HomotopyGroup (Fin (k + 1)) (p.fiber (grassmannBase n q)) e₀ :=
    MulEquiv.ofBijective (TauCeti.TopCat.fibrationBoundaryHom hp e₀)
      ⟨(injective_iff_map_eq_one _).mpr fun a ha ↦ by
          rw [TauCeti.TopCat.coe_fibrationBoundaryHom, ← HomotopyGroup.mk_const_eq_one] at ha
          rw [← HomotopyGroup.mk_const_eq_one]
          exact (TauCeti.TopCat.fibrationBoundary_eq_const_iff_of_subsingleton hp).mp ha,
        by
          rw [TauCeti.TopCat.coe_fibrationBoundaryHom]
          exact TauCeti.TopCat.surjective_fibrationBoundary_of_subsingleton hp⟩
  let eFib : π_ (k + 1) (unitaryGroup (Fin n) ℂ) 1 ≃*
      π_ (k + 1) (p.fiber (grassmannBase n q)) e₀ :=
    HomotopyGroup.homeomorphMulEquivOfEq (grassmannFiberHomeomorph n q)
      (grassmannFiberHomeomorph_one n q)
  exact ((HomotopyGroup.congrMulEquiv (finSuccEquiv (k + 1))).trans eBdy).trans eFib.symm

/-- Stage `n` of true `BU`: `buStage n = finiteGrassmannian ℂ n (2 * n)`
(`\label{def:sct-cbs-bu}`). -/
abbrev buStage (n : ℕ) : Type := finiteGrassmannian ℂ n (2 * n)

private def buStageEquiv (r : ℕ) : finiteGrassmannian ℂ r (r + r) ≃ₜ buStage r where
  toFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul r))).toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul r))).injective
  invFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul r))).symm.toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul r))).symm.injective
  left_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  right_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  continuous_toFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)
  continuous_invFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)

/-- Basepoint of `buStage n` (`\label{def:sct-cbs-bu}`). -/
def buStageBase (n : ℕ) : buStage n := buStageEquiv n (grassmannBase n n)

private lemma buStageEquiv_base (r : ℕ) : buStageEquiv r (grassmannBase r r) = buStageBase r := rfl

private def buFrameStep (n : ℕ) (f : finiteOrthonormalFrame ℂ n (n + n)) :
    finiteOrthonormalFrame ℂ (n + 1) ((n + 1) + (n + 1)) :=
  let hle : n + n ≤ (n + 1) + n := by omega
  ⟨Fin.cons (Pi.single 0 1) (fun i ↦ Fin.cons (0 : ℂ) (Function.ExtendByZero.linearMap ℂ ℂ
      (Fin.castLE hle) (f.1 i))), by
    have hExt : ∀ (v : Fin (n + n) → ℂ) (k : Fin ((n + 1) + n)),
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) v k =
          if hk : k.1 < n + n then v ⟨k.1, hk⟩ else 0 := fun v k ↦ by
      by_cases hk : k.1 < n + n
      · have hmem : k = Fin.castLE hle ⟨k.1, hk⟩ := Fin.ext rfl
        rw [hmem, Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castLE_injective hle)]
        simp [hk]
      · have hnot : k ∉ range (Fin.castLE hle) := by simpa [Fin.range_castLE] using hk
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ v hnot]; simp [hk]
    have hInnerShift (v w : Fin (n + n) → ℂ) :
        inner ℂ
          (WithLp.toLp 2 (Fin.cons (0 : ℂ) (Function.ExtendByZero.linearMap ℂ ℂ
            (Fin.castLE hle) v)) : EuclideanSpace ℂ (Fin ((n + 1) + (n + 1))))
          (WithLp.toLp 2 (Fin.cons (0 : ℂ) (Function.ExtendByZero.linearMap ℂ ℂ
            (Fin.castLE hle) w))) =
        inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + n))) (WithLp.toLp 2 w) := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply]
      change ∑ x : Fin (((n + 1) + n) + 1), _ = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      let eN : Fin (n + n + 1) ≃ Fin ((n + 1) + n) := finCongr (by omega)
      rw [← Fintype.sum_equiv eN _ _ fun k ↦ rfl, Fin.sum_univ_castSucc]
      have hLast : Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) v
          (eN (Fin.last (n + n))) = 0 := by rw [hExt]; simp [eN]
      have hLastW : Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) w
          (eN (Fin.last (n + n))) = 0 := by rw [hExt]; simp [eN]
      rw [hLast, hLastW]
      simp only [zero_mul, zero_add, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hExt, hExt]; simp [eN, k.isLt]
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [Fin.cons_zero, PiLp.inner_apply, RCLike.inner_apply, Pi.single_apply]; simp
    · rw [Fin.cons_zero, Fin.cons_succ, PiLp.inner_apply]
      simp only [RCLike.inner_apply]
      change ∑ x : Fin (((n + 1) + n) + 1), _ = _
      rw [Fin.sum_univ_succ]
      have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp [hne, Fin.succ_ne_zero]
    · rw [Fin.cons_zero, Fin.cons_succ, PiLp.inner_apply]
      simp only [RCLike.inner_apply]
      change ∑ x : Fin (((n + 1) + n) + 1), _ = _
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero]
    · simpa [Fin.succ_inj] using (hInnerShift (f.1 i) (f.1 j)).trans
        (orthonormal_iff_ite.mp f.2 i j)⟩

private lemma continuous_buFrameStep (n : ℕ) : Continuous (buFrameStep n) := by
  let hle : n + n ≤ (n + 1) + n := by omega
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  refine Fin.cases continuous_const (fun i ↦ continuous_pi fun j ↦ ?_) i
  refine Fin.cases continuous_const (fun j ↦ ?_) j
  by_cases hj : j.1 < n + n
  · have hEq : ∀ f : finiteOrthonormalFrame ℂ n (n + n),
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (f.1 i) j =
          f.1 i ⟨j.1, hj⟩ := fun f ↦
      (congrArg (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (f.1 i))
        (Fin.ext rfl : j = Fin.castLE hle ⟨j.1, hj⟩)).trans
        (Function.ExtendByZero.linearMap_apply_of_injective ℂ
          (Fin.castLE_injective hle) (f.1 i) ⟨j.1, hj⟩)
    simp only [Fin.cons_succ, hEq]
    exact (continuous_apply (⟨j.1, hj⟩ : Fin (n + n))).comp
      ((continuous_apply i).comp
        (continuous_subtype_val : Continuous fun f : finiteOrthonormalFrame ℂ n (n + n) ↦ f.1))
  · have hEq : ∀ f : finiteOrthonormalFrame ℂ n (n + n),
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (f.1 i) j = 0 :=
      fun f ↦ Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ (f.1 i)
        (by simpa [Fin.range_castLE] using hj)
    simp only [Fin.cons_succ, hEq]
    exact continuous_const

private lemma buFrameStep_standard (n : ℕ) :
    buFrameStep n (standard ℂ (Nat.le_add_right n n)) =
      standard ℂ (Nat.le_add_right (n + 1) (n + 1)) := by
  let hle : n + n ≤ (n + 1) + n := by omega
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  rw [coe_standard]
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [buFrameStep, Fin.cons_zero, Pi.single_apply]
    have h0 : Fin.castLE (Nat.le_add_right (n + 1) (n + 1)) (0 : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [h0]
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [buFrameStep, Fin.cons_succ, Fin.cons_zero, Pi.single_apply]
      have hne : (0 : Fin ((n + 1) + (n + 1))) ≠
          (Fin.castLE (by omega : n ≤ (n + 1) + n) i).succ := (Fin.succ_ne_zero _).symm
      simp [hne]
    · simp only [buFrameStep, Fin.cons_succ]
      by_cases hj : j.1 < n + n
      · have hEq := (congrArg (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle)
            ((standard ℂ (Nat.le_add_right n n)).1 i))
            (Fin.ext rfl : j = Fin.castLE hle ⟨j.1, hj⟩)).trans
          (Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castLE_injective hle) _ _)
        rw [hEq, coe_standard]
        simp [Pi.single_apply, Fin.ext_iff]
      · have hnot : j ∉ range (Fin.castLE hle) := by simpa [Fin.range_castLE] using hj
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        have hne : j ≠ Fin.castLE (by omega : n ≤ (n + 1) + n) i := fun hEq ↦ by
          have := congrArg Fin.val hEq; simp at this; omega
        simp [hne]

private lemma buFrameStep_smul (n : ℕ) (A : unitaryGroup (Fin n) ℂ)
    (f : finiteOrthonormalFrame ℂ n (n + n)) :
    buFrameStep n (A • f) =
      reindexUnitaryHomeomorph (finCongr (Nat.add_comm 1 n))
        (UnitaryGroup.fromBlocksOne ℂ 1 n A) • buFrameStep n f := by
  let hle : n + n ≤ (n + 1) + n := by omega
  let B := reindexUnitaryHomeomorph (finCongr (Nat.add_comm 1 n))
    (UnitaryGroup.fromBlocksOne ℂ 1 n A)
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  have hLinear (c : Fin n → ℂ) :
      Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (∑ k : Fin n, c k • f.1 k) =
        ∑ k : Fin n, c k • Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (f.1 k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  change (buFrameStep n (A • f)).1 i j = (∑ k : Fin (n + 1), B.1 i k • (buFrameStep n f).1 k) j
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · rw [Fin.sum_univ_succ]
    have h00 : B.1 0 0 = 1 := by
      rw [coe_reindexUnitaryHomeomorph_apply]
      have hz : (finCongr (Nat.add_comm 1 n)).symm 0 = Fin.castAdd n 0 := Fin.ext rfl
      rw [hz, UnitaryGroup.fromBlocksOne_apply_castAdd_castAdd]; simp
    have hRest : ∑ k : Fin n, B.1 0 k.succ • (buFrameStep n f).1 k.succ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0k : B.1 0 k.succ = 0 := by
        rw [coe_reindexUnitaryHomeomorph_apply]
        have hz : (finCongr (Nat.add_comm 1 n)).symm 0 = Fin.castAdd n 0 := Fin.ext rfl
        have hk : (finCongr (Nat.add_comm 1 n)).symm k.succ = Fin.natAdd 1 k :=
          Fin.ext (by simp; omega)
        rw [hz, hk, UnitaryGroup.fromBlocksOne_apply_castAdd_natAdd]
      rw [h0k, zero_smul]
    rw [h00, one_smul, hRest, add_zero]; rfl
  · rw [Fin.sum_univ_succ]
    have hi0 : B.1 i.succ 0 = 0 := by
      rw [coe_reindexUnitaryHomeomorph_apply]
      have hz : (finCongr (Nat.add_comm 1 n)).symm 0 = Fin.castAdd n 0 := Fin.ext rfl
      have hi : (finCongr (Nat.add_comm 1 n)).symm i.succ = Fin.natAdd 1 i :=
        Fin.ext (by simp; omega)
      rw [hi, hz, UnitaryGroup.fromBlocksOne_apply_natAdd_castAdd]
    rw [hi0, zero_smul, zero_add]
    have hSum : ∑ k : Fin n, B.1 i.succ k.succ • (buFrameStep n f).1 k.succ =
        ∑ k : Fin n, A.1 i k • (buFrameStep n f).1 k.succ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hik : B.1 i.succ k.succ = A.1 i k := by
        rw [coe_reindexUnitaryHomeomorph_apply]
        have hi : (finCongr (Nat.add_comm 1 n)).symm i.succ = Fin.natAdd 1 i :=
          Fin.ext (by simp; omega)
        have hk : (finCongr (Nat.add_comm 1 n)).symm k.succ = Fin.natAdd 1 k :=
          Fin.ext (by simp; omega)
        rw [hi, hk, UnitaryGroup.fromBlocksOne_apply_natAdd_natAdd]
      rw [hik]
    rw [hSum]
    simp only [buFrameStep, finiteOrthonormalFrame.coe_smul, Fin.cons_succ, hLinear]
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [Finset.sum_apply]
    · simp [Finset.sum_apply, Pi.smul_apply]

/-- Transition map `buStep n : Gr_n(ℂ^{2n}) → Gr_{n+1}(ℂ^{2n+2})` (`\label{def:sct-cbs-bu}`). -/
@[expose] def buStep (n : ℕ) (V : buStage n) : buStage (n + 1) :=
  ambientStabilization (rankStabilization V)

private lemma mem_buStageEquiv_iff (r : ℕ) (V : finiteGrassmannian ℂ r (r + r))
    (v : Fin (2 * r) → ℂ) :
    v ∈ (buStageEquiv r V).1 ↔ v ∘ (finCongr (two_mul r)).symm ∈ V.1 := by
  change v ∈ (finiteGrassmannian.map _ _ V).1 ↔ _
  rw [finiteGrassmannian.coe_map, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul r)) w) ∘
        (finCongr (two_mul r)).symm ∈ V.1
    have hEq : (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul r)) w) ∘
        (finCongr (two_mul r)).symm = w := funext fun i ↦ by simp [LinearEquiv.funCongrLeft]
    rwa [hEq]
  · intro hv
    refine ⟨v ∘ (finCongr (two_mul r)).symm, hv, funext fun i ↦ by
      simp [LinearEquiv.funCongrLeft]⟩

private lemma buStep_eq_grassmannProj (n : ℕ) (f : finiteOrthonormalFrame ℂ n (n + n)) :
    buStep n (buStageEquiv n (grassmannProj n n f)) =
      buStageEquiv (n + 1) (grassmannProj (n + 1) (n + 1) (buFrameStep n f)) := by
  let hle : n + n ≤ (n + 1) + n := by omega
  refine Subtype.ext <| Submodule.ext fun v ↦ ?_
  change v ∈ (ambientStabilization (rankStabilization (buStageEquiv n (grassmannProj n n f)))).1 ↔
    v ∈ (buStageEquiv (n + 1) (grassmannProj (n + 1) (n + 1) (buFrameStep n f))).1
  rw [mem_ambientStabilization, mem_rankStabilization, mem_buStageEquiv_iff, mem_buStageEquiv_iff,
    grassmannProj, grassmannProj, coe_frameSpan, coe_frameSpan,
    Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨⟨c, hc⟩, hlast⟩
    refine ⟨Fin.cons (v 0) c, funext fun j ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, coe_toFullRankFrame, buFrameStep,
        Fin.cons_zero, Fin.cons_succ, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero, Function.comp_apply]
      exact congrArg v (Fin.ext rfl)
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, coe_toFullRankFrame, buFrameStep,
        Fin.cons_zero, Fin.cons_succ, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, smul_zero,
        zero_add, Function.comp_apply]
      by_cases hj : j.1 < n + n
      · have hvc := congrFun hc ⟨j.1, hj⟩
        simp only [Finset.sum_apply, Pi.smul_apply, coe_toFullRankFrame, Function.comp_apply,
          Fin.tail, Fin.init] at hvc
        have hEq (i : Fin n) : Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (f.1 i) j =
            f.1 i ⟨j.1, hj⟩ :=
          (congrArg (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE hle) (f.1 i))
            (Fin.ext rfl : j = Fin.castLE hle ⟨j.1, hj⟩)).trans
            (Function.ExtendByZero.linearMap_apply_of_injective ℂ
              (Fin.castLE_injective hle) (f.1 i) ⟨j.1, hj⟩)
        simp only [hEq]
        exact hvc.trans (congrArg v (Fin.ext (by simp [finCongr])))
      · have hnot : j ∉ range (Fin.castLE hle) := by simpa [Fin.range_castLE] using hj
        simp only [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot, smul_zero,
          Finset.sum_const_zero]
        have hjlt : j.1 < (n + 1) + n := j.isLt
        have hjlast : (finCongr (two_mul (n + 1))).symm j.succ = Fin.last (2 * n + 1) :=
          Fin.ext (by simp [finCongr]; omega)
        rw [hjlast]; exact hlast.symm
  · rintro ⟨c, hc⟩
    refine ⟨⟨Fin.tail c, funext fun j ↦ ?_⟩, ?_⟩
    · have h1 := congrFun hc (Fin.castLE hle j).succ
      rw [Fin.sum_univ_succ] at h1
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, coe_toFullRankFrame, buFrameStep,
        Fin.cons_zero, Fin.cons_succ, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, smul_zero,
        zero_add, Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castLE_injective hle),
        Function.comp_apply, Fin.tail, Fin.init] at h1 ⊢
      exact h1.trans (congrArg v (Fin.ext (by simp [finCongr])))
    · have hlastIdx : (⟨n + n, by omega⟩ : Fin ((n + 1) + n)) ∉ range (Fin.castLE hle) := by
        simp [Fin.range_castLE]
      have h1 := congrFun hc (⟨n + n, by omega⟩ : Fin ((n + 1) + n)).succ
      rw [Fin.sum_univ_succ] at h1
      have hEqLast : (finCongr (two_mul (n + 1))).symm
          (⟨n + n, by omega⟩ : Fin ((n + 1) + n)).succ = Fin.last (2 * n + 1) :=
        Fin.ext (by simp [finCongr]; omega)
      rw [Function.comp_apply, hEqLast] at h1
      simpa only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, coe_toFullRankFrame, buFrameStep,
        Fin.cons_zero, Fin.cons_succ, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, smul_zero,
        zero_add, Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hlastIdx,
        Finset.sum_const_zero] using h1.symm

private lemma isClosedEmbedding_buStep (n : ℕ) : IsClosedEmbedding (buStep n) :=
  (isClosedEmbedding_ambientStabilization (𝕜 := ℂ)).comp
    (isClosedEmbedding_rankStabilization (𝕜 := ℂ))

/-- `buStep` preserves the canonical stage basepoints (`\label{def:sct-cbs-bu}`). -/
@[simp] theorem buStep_base (n : ℕ) : buStep n (buStageBase n) = buStageBase (n + 1) := by
  have h := buStep_eq_grassmannProj n (standard ℂ (Nat.le_add_right n n))
  rw [buFrameStep_standard] at h
  exact h

private lemma bijective_homotopyGroup_buStep {k n : ℕ} (hk : 1 ≤ k) (hkn : k < 2 * n) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin (k + 1)) ⟨buStep n, (isClosedEmbedding_buStep n).continuous⟩
        (buStep_base n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let p₁ : TopCat.of (finiteOrthonormalFrame ℂ n (n + n)) ⟶
      TopCat.of (finiteGrassmannian ℂ n (n + n)) :=
    TopCat.ofHom ⟨grassmannProj n n, continuous_grassmannProj n n⟩
  let p₂ : TopCat.of (finiteOrthonormalFrame ℂ (n + 1) ((n + 1) + (n + 1))) ⟶
      TopCat.of (finiteGrassmannian ℂ (n + 1) ((n + 1) + (n + 1))) :=
    TopCat.ofHom ⟨grassmannProj (n + 1) (n + 1), continuous_grassmannProj (n + 1) (n + 1)⟩
  let stepG : TopCat.of (finiteGrassmannian ℂ n (n + n)) ⟶
      TopCat.of (finiteGrassmannian ℂ (n + 1) ((n + 1) + (n + 1))) :=
    TopCat.ofHom ⟨fun V ↦ (buStageEquiv (n + 1)).symm (buStep n (buStageEquiv n V)),
      (buStageEquiv (n + 1)).symm.continuous.comp
        ((isClosedEmbedding_buStep n).continuous.comp (buStageEquiv n).continuous)⟩
  let stepF : TopCat.of (finiteOrthonormalFrame ℂ n (n + n)) ⟶
      TopCat.of (finiteOrthonormalFrame ℂ (n + 1) ((n + 1) + (n + 1))) :=
    TopCat.ofHom ⟨buFrameStep n, continuous_buFrameStep n⟩
  have hSq : CommSq stepF p₁ p₂ stepG := ⟨TopCat.hom_ext <| ContinuousMap.ext fun f ↦ by
    apply (buStageEquiv (n + 1)).injective
    change buStageEquiv (n + 1) (grassmannProj (n + 1) (n + 1) (buFrameStep n f)) =
      buStageEquiv (n + 1) ((buStageEquiv (n + 1)).symm
        (buStep n (buStageEquiv n (grassmannProj n n f))))
    rw [Homeomorph.apply_symm_apply]
    exact (buStep_eq_grassmannProj n f).symm⟩
  have hBaseF : stepF (standard ℂ (Nat.le_add_right n n)) =
      standard ℂ (Nat.le_add_right (n + 1) (n + 1)) := buFrameStep_standard n
  have hBaseG : stepG (grassmannBase n n) = grassmannBase (n + 1) (n + 1) := by
    change (p₁ ≫ stepG) (standard ℂ (Nat.le_add_right n n)) = _
    rw [← hSq.w]; exact congrArg p₂ hBaseF
  have hFibComm : ∀ A : unitaryGroup (Fin n) ℂ,
      (hSq.fiberMap (grassmannBase n n) (grassmannFiberHomeomorph n n A)).1 =
        (grassmannFiberHomeomorph (n + 1) (n + 1)
          (reindexUnitaryHomeomorph (finCongr (Nat.add_comm 1 n))
            (UnitaryGroup.fromBlocksOne ℂ 1 n A))).1 := fun A ↦ by
    rw [CommSq.fiberMap_apply_coe]
    exact (buFrameStep_smul n A _).trans (congrArg _ (buFrameStep_standard n))
  have hp₁ := grassmannProj_mem_serreFibrations n n
  have hp₂ := grassmannProj_mem_serreFibrations (n + 1) (n + 1)
  have hNat := TauCeti.TopCat.fibrationBoundary_map hSq hp₁ hp₂
    (N := Fin (m + 1)) (e := ⟨standard ℂ (Nat.le_add_right n n), rfl⟩)
  have hFibBij : Function.Bijective (HomotopyGroup.map (N := Fin (m + 1))
      (hSq.fiberMap (grassmannBase n n)).hom
      (rfl : hSq.fiberMap (grassmannBase n n) ⟨standard ℂ (Nat.le_add_right n n), rfl⟩ = _)) := by
    let φ₁ := grassmannFiberHomeomorph n n
    let φ₂₀ := grassmannFiberHomeomorph (n + 1) (n + 1)
    let φ₂ : unitaryGroup (Fin (n + 1)) ℂ ≃ₜ p₂.fiber (stepG (grassmannBase n n)) :=
      { toFun := fun A ↦ ⟨(φ₂₀ A).1, by rw [hBaseG]; exact (φ₂₀ A).2⟩
        invFun := fun x ↦ φ₂₀.symm ⟨x.1, by rw [← hBaseG]; exact x.2⟩
        left_inv := fun A ↦ φ₂₀.left_inv A
        right_inv := fun x ↦ Subtype.ext <| by
          change (φ₂₀ (φ₂₀.symm ⟨x.1, by rw [← hBaseG]; exact x.2⟩)).1 = x.1
          rw [Homeomorph.apply_symm_apply]
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp φ₂₀.continuous)
          (fun A ↦ by rw [hBaseG]; exact (φ₂₀ A).2)
        continuous_invFun := φ₂₀.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val (fun x ↦ by rw [← hBaseG]; exact x.2)) }
    let eRe := reindexUnitaryHomeomorph (finCongr (Nat.add_comm 1 n))
    let jU : C(unitaryGroup (Fin n) ℂ, unitaryGroup (Fin (n + 1)) ℂ) :=
      (⟨eRe, eRe.continuous⟩ : C(_, _)).comp
        ⟨UnitaryGroup.fromBlocksOne ℂ 1 n, UnitaryGroup.continuous_fromBlocksOne n⟩
    have hjU_conn : jU.IsNConnected (2 * n) :=
      (eRe.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (2 * n)).comp
        (isNConnected_unitary_fromBlocksOne 1 n)
    have hComp : (hSq.fiberMap (grassmannBase n n)).hom.comp ⟨φ₁, φ₁.continuous⟩ =
        (⟨φ₂, φ₂.continuous⟩ : C(_, _)).comp jU :=
      ContinuousMap.ext fun A ↦ Subtype.ext (hFibComm A)
    have hBJ : Function.Bijective (HomotopyGroup.map (N := Fin (m + 1)) jU rfl) :=
      ⟨hjU_conn.injective (m + 1) hkn 1, hjU_conn.surjective (m + 1) (le_of_lt hkn) 1⟩
    have hPt : hSq.fiberMap (grassmannBase n n) (φ₁ 1) = φ₂ (jU 1) := Subtype.ext (hFibComm 1)
    have hPt' : φ₂ (jU 1) = (hSq.fiberMap (grassmannBase n n)).hom
        ⟨standard ℂ (Nat.le_add_right n n), Set.mem_singleton_iff.mpr rfl⟩ := by
      rw [← hPt, grassmannFiberHomeomorph_one]
    have hEqComp :
        HomotopyGroup.map (N := Fin (m + 1)) (hSq.fiberMap (grassmannBase n n)).hom
          (rfl : (hSq.fiberMap (grassmannBase n n)).hom
            ⟨standard ℂ (Nat.le_add_right n n), Set.mem_singleton_iff.mpr rfl⟩ = _) ∘
        HomotopyGroup.map (N := Fin (m + 1)) ⟨φ₁, φ₁.continuous⟩
          (grassmannFiberHomeomorph_one n n) =
        HomotopyGroup.map (N := Fin (m + 1)) ⟨φ₂, φ₂.continuous⟩ hPt' ∘
        HomotopyGroup.map (N := Fin (m + 1)) jU rfl := funext fun a ↦ by
      rw [Function.comp_apply, Function.comp_apply,
        HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
      exact HomotopyGroup.map_congr hComp _ _ a
    have hR : Function.Bijective
        (HomotopyGroup.map (N := Fin (m + 1)) ⟨φ₂, φ₂.continuous⟩ hPt' ∘
          HomotopyGroup.map (N := Fin (m + 1)) jU rfl) :=
      (HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 1)) φ₂ hPt').bijective.comp hBJ
    rw [← hEqComp] at hR
    exact (Function.Bijective.of_comp_iff _
      (HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 1)) φ₁
        (grassmannFiberHomeomorph_one n n)).bijective).mp hR
  have hBdyOf : ∀ {r : ℕ} (hp : TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨grassmannProj r r, continuous_grassmannProj r r⟩ :
        TopCat.of (finiteOrthonormalFrame ℂ r (r + r)) ⟶
          TopCat.of (finiteGrassmannian ℂ r (r + r))))
      {b : finiteGrassmannian ℂ r (r + r)} (e : (TopCat.ofHom ⟨grassmannProj r r,
        continuous_grassmannProj r r⟩ : TopCat.of _ ⟶ TopCat.of _).fiber b), m + 1 < 2 * r →
      Function.Bijective (TauCeti.TopCat.fibrationBoundary hp (N := Fin (m + 1)) (e := e)) := by
    intro r hp b e hr
    have _ : Subsingleton (HomotopyGroup (Option (Fin (m + 1)))
        (finiteOrthonormalFrame ℂ r (r + r)) e.1) :=
      subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right r r) _
    have _ : Subsingleton (HomotopyGroup (Fin (m + 1)) (finiteOrthonormalFrame ℂ r (r + r)) e.1) :=
      subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right r r) _
    rw [← TauCeti.TopCat.coe_fibrationBoundaryHom]
    exact ⟨(injective_iff_map_eq_one _).mpr fun a ha ↦ by
        rw [TauCeti.TopCat.coe_fibrationBoundaryHom, ← HomotopyGroup.mk_const_eq_one] at ha
        rw [← HomotopyGroup.mk_const_eq_one]
        exact (TauCeti.TopCat.fibrationBoundary_eq_const_iff_of_subsingleton hp).mp ha,
      by rw [TauCeti.TopCat.coe_fibrationBoundaryHom]
         exact TauCeti.TopCat.surjective_fibrationBoundary_of_subsingleton hp⟩
  have hBdy1 := hBdyOf hp₁ ⟨standard ℂ (Nat.le_add_right n n), rfl⟩ hkn
  have hBdy2 := hBdyOf hp₂
    (hSq.fiberMap (grassmannBase n n) ⟨standard ℂ (Nat.le_add_right n n), rfl⟩) (by omega)
  have hStepGOpt : Function.Bijective (HomotopyGroup.map (N := Option (Fin (m + 1)))
      stepG.hom (rfl : stepG (grassmannBase n n) = stepG (grassmannBase n n))) := by
    have hFun : TauCeti.TopCat.fibrationBoundary hp₂
          (hSq.fiberMap (grassmannBase n n) ⟨standard ℂ (Nat.le_add_right n n), rfl⟩) ∘
        HomotopyGroup.map (N := Option (Fin (m + 1))) stepG.hom rfl =
        HomotopyGroup.map (N := Fin (m + 1)) (hSq.fiberMap (grassmannBase n n)).hom rfl ∘
        TauCeti.TopCat.fibrationBoundary hp₁ ⟨standard ℂ (Nat.le_add_right n n), rfl⟩ :=
      funext fun a ↦ hNat a
    exact (Function.Bijective.of_comp_iff' hBdy2 _).mp (hFun.symm ▸ hFibBij.comp hBdy1)
  have hStepGFin : Function.Bijective (HomotopyGroup.map (N := Fin (m + 2))
      stepG.hom (rfl : stepG (grassmannBase n n) = stepG (grassmannBase n n))) := by
    rw [HomotopyGroup.map_eq_congrEquiv_symm_comp stepG.hom rfl (finSuccEquiv (m + 1))]
    exact (Equiv.bijective _).comp (hStepGOpt.comp (Equiv.bijective _))
  have hConj : (⟨buStep n, (isClosedEmbedding_buStep n).continuous⟩ :
      C(buStage n, buStage (n + 1))) =
      (⟨buStageEquiv (n + 1), (buStageEquiv (n + 1)).continuous⟩ : C(_, _)).comp
        (stepG.hom.comp ⟨(buStageEquiv n).symm, (buStageEquiv n).symm.continuous⟩) :=
    ContinuousMap.ext fun V ↦ by simp [stepG]
  have hBaseEq : (buStageEquiv n).symm (buStageBase n) = grassmannBase n n :=
    (buStageEquiv n).symm_apply_eq.mpr (buStageEquiv_base n).symm
  have hStepBase : ((⟨buStageEquiv (n + 1), (buStageEquiv (n + 1)).continuous⟩ : C(_, _)).comp
      (stepG.hom.comp ⟨(buStageEquiv n).symm, (buStageEquiv n).symm.continuous⟩)) (buStageBase n) =
      buStageBase (n + 1) := by simp [stepG, buStep_base]
  refine (HomotopyGroup.bijective_map_congr hConj (buStep_base n) hStepBase).mpr ?_
  have hComp : HomotopyGroup.map (N := Fin (m + 2))
      ((⟨buStageEquiv (n + 1), (buStageEquiv (n + 1)).continuous⟩ : C(_, _)).comp
        (stepG.hom.comp ⟨(buStageEquiv n).symm, (buStageEquiv n).symm.continuous⟩))
      hStepBase =
      HomotopyGroup.map (N := Fin (m + 2))
        ⟨buStageEquiv (n + 1), (buStageEquiv (n + 1)).continuous⟩
        (by rw [← hBaseEq]; simp [stepG, buStep_base]) ∘
      HomotopyGroup.map (N := Fin (m + 2)) stepG.hom
        (rfl : stepG (grassmannBase n n) = stepG (grassmannBase n n)) ∘
      HomotopyGroup.map (N := Fin (m + 2))
        ⟨(buStageEquiv n).symm, (buStageEquiv n).symm.continuous⟩ hBaseEq :=
    funext fun a ↦ by
      simp only [Function.comp_apply]
      rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
      exact HomotopyGroup.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ a
  rw [hComp]
  exact (HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 2)) (buStageEquiv (n + 1))
      (by rw [← hBaseEq]; simp [stepG, buStep_base])).bijective.comp
    (hStepGFin.comp (HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 2))
      (buStageEquiv n).symm hBaseEq).bijective)
/-- **True Topological Classifying Space $BU = \varinjlim_n \mathrm{Gr}_n(\mathbb{C}^{2n})$**
in `TopCat.{0}` (NOT a generalized Eilenberg–MacLane space!) (`\label{def:sct-cbs-bu}`). -/
@[expose] def complexBU : TopCat.{0} := TopCat.of (SeqColimit buStep)
/-- Canonical basepoint of `complexBU` (`\label{def:sct-cbs-bu}`). -/
@[expose] def complexBUBase : complexBU := seqIncl buStep 0 (buStageBase 0)
/-- Canonical stage inclusion `Gr_n(ℂ^{2n}) ↪ complexBU` (`\label{def:sct-cbs-bu}`). -/
def buStageToComplexBU (n : ℕ) : TopCat.of (buStage n) ⟶ complexBU :=
  TopCat.ofHom ⟨seqIncl buStep n, continuous_seqIncl buStep n⟩
/-- `buStageToComplexBU n` preserves the basepoint (`\label{def:sct-cbs-bu}`). -/
@[simp] theorem buStageToComplexBU_base (n : ℕ) :
    buStageToComplexBU n (buStageBase n) = complexBUBase := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change seqIncl buStep (n + 1) (buStageBase (n + 1)) = complexBUBase
    rw [← buStep_base n]; exact (seqIncl_step buStep n (buStageBase n)).trans ih

/-- `Gr_n(ℂ^{n+q})` is path-connected and simply connected for `q ≥ 1`
(`\label{thm:sct-cbs-bu-bott}`). -/
theorem subsingleton_pi0_and_pi1_grassmann {n q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (π_ 0 (finiteGrassmannian ℂ n (n + q)) (grassmannBase n q)) ∧
      Subsingleton (π_ 1 (finiteGrassmannian ℂ n (n + q)) (grassmannBase n q)) := by
  have hPC : PathConnectedSpace (finiteOrthonormalFrame ℂ n (n + q)) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (standard ℂ (Nat.le_add_right n q))).mpr
      (subsingleton_homotopyGroup_complexStiefel (by simp) (Nat.le_add_right n q) _)
  have hPCG : PathConnectedSpace (finiteGrassmannian ℂ n (n + q)) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (grassmannBase n q)).mpr <| by
      let p : TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶
          TopCat.of (finiteGrassmannian ℂ n (n + q)) :=
        TopCat.ofHom ⟨grassmannProj n q, continuous_grassmannProj n q⟩
      have hConn := (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
        (grassmannProj_mem_serreFibrations n q) 0).mpr fun b ↦
          ⟨by obtain ⟨f, hf⟩ := frameSpan_toFullRankFrame_surjective b; exact ⟨⟨f, hf⟩⟩,
            fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
      have _ := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
        (standard ℂ (Nat.le_add_right n q))).mp hPC
      exact (hConn.surjective 0 le_rfl (standard ℂ (Nat.le_add_right n q))).subsingleton
  refine ⟨(pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).mp hPCG, ?_⟩
  let p : TopCat.of (finiteOrthonormalFrame ℂ n (n + q)) ⟶
      TopCat.of (finiteGrassmannian ℂ n (n + q)) :=
    TopCat.ofHom ⟨grassmannProj n q, continuous_grassmannProj n q⟩
  have hConn1 : p.hom.IsNConnected 1 :=
    (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
      (grassmannProj_mem_serreFibrations n q) 1).mpr fun b ↦ by
        obtain ⟨f, hf⟩ := frameSpan_toFullRankFrame_surjective b
        refine ⟨⟨⟨f, hf⟩⟩, fun e k hk ↦ ?_⟩
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        have hFibB : PathConnectedSpace (p.fiber b) := by
          have _ := pathConnectedSpace_unitaryGroup_complex n
          let φ : unitaryGroup (Fin n) ℂ → p.fiber b := fun B ↦
            ⟨B • f, Set.mem_singleton_iff.mpr ((frameSpan_toFullRankFrame_smul B f).trans hf)⟩
          have hφCont : Continuous φ := Continuous.subtype_mk
            (continuous_unitary_smul_frame.comp (continuous_id.prodMk continuous_const)) _
          have hφSurj : Function.Surjective φ := fun ⟨g, hg⟩ ↦ by
            obtain ⟨B, hB⟩ := frameSpan_toFullRankFrame_eq_iff.mp
              ((Set.mem_singleton_iff.mp hg).trans hf.symm).symm
            exact ⟨B, Subtype.ext hB⟩
          exact hφSurj.pathConnectedSpace hφCont
        exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).mp hFibB
  have _ : Subsingleton (π_ 1 (finiteOrthonormalFrame ℂ n (n + q))
      (standard ℂ (Nat.le_add_right n q))) :=
    subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right n q) _
  exact (hConn1.surjective 1 le_rfl (standard ℂ (Nat.le_add_right n q))).subsingleton

/-- `complexBU` is path-connected (`\label{thm:sct-cbs-bu-bott}`). -/
theorem pathConnectedSpace_complexBU : PathConnectedSpace complexBU := by
  refine ⟨⟨complexBUBase⟩, fun x y ↦ ?_⟩
  have hJoin (z : complexBU) : Joined complexBUBase z := by
    refine Quotient.inductionOn z fun ⟨n, V⟩ ↦ ?_
    let n' := max n 1
    let V' : buStage n' := seqTrans buStep (le_max_left n 1) V
    have hEq : (Quotient.mk (seqColimitSetoid buStep) ⟨n, V⟩ : complexBU) =
        seqIncl buStep n' V' := (seqIncl_seqTrans buStep (le_max_left n 1) V).symm
    rw [hEq, ← buStageToComplexBU_base n']
    have hPC : PathConnectedSpace (buStage n') := by
      have _ := (subsingleton_pi0_and_pi1_grassmann (n := n') (q := n') (le_max_right n 1)).1
      have _ := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
        (grassmannBase n' n')).mpr inferInstance
      exact (buStageEquiv n').surjective.pathConnectedSpace (buStageEquiv n').continuous
    exact (PathConnectedSpace.joined (buStageBase n') V').map (continuous_seqIncl buStep n')
  exact (hJoin x).symm.trans (hJoin y)

/-- `complexBU` is simply connected (`Subsingleton (π_ 1 complexBU complexBUBase)`)
(`\label{thm:sct-cbs-bu-bott}`). -/
theorem subsingleton_pi1_complexBU : Subsingleton (π_ 1 complexBU complexBUBase) := by
  refine ⟨fun a b ↦ ?_⟩
  have hEq1 (c : π_ 1 complexBU complexBUBase) : c = ⟦GenLoop.const⟧ := by
    obtain ⟨G, rfl⟩ := Quotient.exists_rep c
    obtain ⟨N, GN, hGN⟩ := exists_factor_seqIncl_of_compact buStep isClosedEmbedding_buStep G.1
    let M := max N 1
    let GM_raw : C(I^(Fin 1), buStage M) :=
      (⟨seqTrans buStep (le_max_left N 1),
        continuous_seqTrans buStep (fun r ↦ (isClosedEmbedding_buStep r).continuous)
          (le_max_left N 1)⟩ : C(buStage N, buStage M)).comp GN
    have hInj := seqIncl_injective buStep (fun r ↦ (isClosedEmbedding_buStep r).injective) M
    have hGM_incl : ∀ y, seqIncl buStep M (GM_raw y) = G y := fun y ↦
      (seqIncl_seqTrans buStep (le_max_left N 1) (GN y)).trans (ContinuousMap.congr_fun hGN y)
    let GM : Ω^ (Fin 1) (buStage M) (buStageBase M) := ⟨GM_raw, fun y hy ↦ hInj <|
      (hGM_incl y).trans <| (GenLoop.boundary G y hy).trans (buStageToComplexBU_base M).symm⟩
    have hSubM : Subsingleton (π_ 1 (buStage M) (buStageBase M)) := by
      have _ := (subsingleton_pi0_and_pi1_grassmann (n := M) (q := M) (le_max_right N 1)).2
      exact (HomotopyGroup.homeomorphEquivOfEq (N := Fin 1) (buStageEquiv M)
        (buStageEquiv_base M)).symm.subsingleton
    have hNull : GenLoop.Homotopic GM GenLoop.const :=
      Quotient.exact (hSubM.elim ⟦GM⟧ ⟦GenLoop.const⟧)
    obtain ⟨H⟩ := hNull
    refine Quotient.sound ⟨{
      toFun := fun p ↦ seqIncl buStep M (H p)
      continuous_toFun := (continuous_seqIncl buStep M).comp H.continuous
      map_zero_left := fun y ↦ (congrArg (seqIncl buStep M) (H.apply_zero y)).trans (hGM_incl y)
      map_one_left := fun y ↦ (congrArg (seqIncl buStep M) (H.apply_one y)).trans
        (buStageToComplexBU_base M)
      prop' := fun t y hy ↦ (congrArg (seqIncl buStep M) (H.prop' t y hy)).trans (hGM_incl y) }⟩
  exact (hEq1 a).trans (hEq1 b).symm

/-- **Stable Homotopy Isomorphism** `π_{k+1}(Gr_n(ℂ^{2n})) ≃* π_{k+1}(BU)` for `1 ≤ k < 2 * n`
(`\label{thm:sct-cbs-bu-bott}`). -/
def buStagePiMulEquivComplexBU {k n : ℕ} (hk : 1 ≤ k) (hkn : k < 2 * n) :
    π_ (k + 1) (buStage n) (buStageBase n) ≃* π_ (k + 1) complexBU complexBUBase :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom (N := Fin (k + 1)) (buStageToComplexBU n).hom (buStageToComplexBU_base n))
    ((HomotopyGroup.bijective_map_congr
      (f₁ := ⟨seqIncl buStep n, continuous_seqIncl buStep n⟩)
      (f₂ := (buStageToComplexBU n).hom) rfl rfl (buStageToComplexBU_base n)).mp <|
      bijective_homotopyGroup_seqIncl buStep isClosedEmbedding_buStep buStageBase buStep_base
        (k := k + 1) (N₀ := n) fun r hnr ↦ bijective_homotopyGroup_buStep hk (by omega))

/-- **Unconditional Complex Bott Periodicity on True $BU$ (Odd Vanishing)**:
`Subsingleton (π_{2 * m + 1} complexBU complexBUBase)` for ALL `m : ℕ`
(`\label{thm:sct-cbs-bu-bott}`). -/
theorem subsingleton_homotopyGroup_odd_complexBU (m : ℕ) :
    Subsingleton (π_ (2 * m + 1) complexBU complexBUBase) := by
  cases m with
  | zero => exact subsingleton_pi1_complexBU
  | succ m =>
    let N := m + 2
    have _ := subsingleton_homotopyGroup_even_unitaryGroup (m := m + 1) (n := N) (by omega)
    let e1 := grassmannPiMulEquivUnitary (n := N) (q := N) (k := 2 * m + 1) (by omega)
    let e2 := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (2 * m + 3))
      (buStageEquiv N) (buStageEquiv_base N)
    let e3 := buStagePiMulEquivComplexBU (k := 2 * m + 2) (n := N) (by omega) (by omega)
    exact ((e3.symm.trans e2.symm).trans e1).toEquiv.subsingleton

/-- **Unconditional Complex Bott Periodicity on True $BU$ (Even $\mathbb{Z}$)**:
`Additive (π_{2 * m + 2} complexBU complexBUBase) ≃+ ℤ` for ALL `m : ℕ`
(`\label{thm:sct-cbs-bu-bott}`). -/
def homotopyGroupEvenComplexBUEquivInt (m : ℕ) :
    Additive (π_ (2 * m + 2) complexBU complexBUBase) ≃+ ℤ := by
  let N := m + 2
  let e1 := grassmannPiMulEquivUnitary (n := N) (q := N) (k := 2 * m) (by omega)
  let e2 := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (2 * m + 2))
    (buStageEquiv N) (buStageEquiv_base N)
  let e3 := buStagePiMulEquivComplexBU (k := 2 * m + 1) (n := N) (by omega) (by omega)
  exact (MulEquiv.toAdditive ((e3.symm.trans e2.symm).trans e1)).trans
    (homotopyGroupOddUnitaryEquivInt (m := m) (n := N) (by omega))
/-- Multiplicative form `π_{2 * m + 2}(complexBU) ≃* Multiplicative ℤ`
(`\label{thm:sct-cbs-bu-bott}`). -/
def complexBUPiEquiv (m : ℕ) : π_ (2 * m + 2) complexBU complexBUBase ≃* Multiplicative ℤ :=
  AddEquiv.toMultiplicative (homotopyGroupEvenComplexBUEquivInt m)
/-- **True Adams Homotopy Fiber Theorem on `complexBU`** (ZERO GEM substitution):
for any pointed continuous map `φ : complexBU ⟶ complexBU` acting on `π_{2m+2}(complexBU) ≃ ℤ`
as multiplication by `q^{m+1} - 1` (`q ≥ 2`), `MappingPathFiber φ` has `π_{2i-2} = 0` and
`π_{2i-3} ≃* Multiplicative (ZMod (q^{i-1} - 1))` (`i ≥ 2`) (`\label{thm:sct-cbs-adams-fiber}`). -/
theorem complexBU_adams_fiber_structure (φ : complexBU ⟶ complexBU)
    (hφ : φ complexBUBase = complexBUBase) {q : ℕ} (hq : 2 ≤ q)
    (hact : ∀ (m : ℕ) (a : π_ (2 * m + 2) complexBU complexBUBase),
      complexBUPiEquiv m (HomotopyGroup.map φ.hom hφ a) =
        Multiplicative.ofAdd
          (adamsPsiSubOneHom q (m + 1) (Multiplicative.toAdd (complexBUPiEquiv m a))))
    {i : ℕ} (hi : 2 ≤ i) :
    let F := TopCat.of (MappingPathFiber φ.hom (φ complexBUBase))
    let f₀ : F := (TopCat.Hom.homotopyFiberBasepoint φ complexBUBase).1
    Subsingleton (π_ (2 * i - 2) F f₀) ∧
      Nonempty (π_ (2 * (i - 2) + 1) F f₀ ≃* Multiplicative (ZMod (adamsOrder q (i - 1)))) ∧
      Finite (π_ (2 * i - 3) F f₀) ∧
      Nat.card (π_ (2 * i - 3) F f₀) = q ^ (i - 1) - 1 ∧
      ∀ g : π_ (2 * (i - 2) + 1) F f₀,
        g ^ (q ^ (i - 1) - 1) = (1 : π_ (2 * (i - 2) + 1) F f₀) :=
  FinitePlusLoc.quillen_adams_fiber_structure φ hφ
    (𝟙 (TopCat.of (MappingPathFiber φ.hom (φ complexBUBase)))) rfl
    ContinuousMap.IsWeakHomotopyEquivalence.id
    subsingleton_homotopyGroup_odd_complexBU complexBUPiEquiv hq hact hi

/-- Concrete ground witnesses on `U(∞)` and true `BU` (`\label{prop:sct-cbs-ground}`). -/
theorem ground_complexBottSpace :
    Subsingleton (π_ 0 complexU complexUBase) ∧
      Nonempty (Additive (π_ 1 complexU complexUBase) ≃+ ℤ) ∧
      Subsingleton (π_ 2 complexU complexUBase) ∧
      Subsingleton (π_ 1 complexBU complexBUBase) ∧
      Nonempty (Additive (π_ 2 complexBU complexBUBase) ≃+ ℤ) ∧
      Subsingleton (π_ 3 complexBU complexBUBase) ∧
      Nonempty (Additive (π_ 4 complexBU complexBUBase) ≃+ ℤ) :=
  ⟨subsingleton_homotopyGroup_even_complexU 0, ⟨homotopyGroupOddComplexUEquivInt 0⟩,
   subsingleton_homotopyGroup_even_complexU 1, subsingleton_homotopyGroup_odd_complexBU 0,
   ⟨homotopyGroupEvenComplexBUEquivInt 0⟩, subsingleton_homotopyGroup_odd_complexBU 1,
   ⟨homotopyGroupEvenComplexBUEquivInt 1⟩⟩

/-- Sharpness: `Gr_0(ℂ^0)` is a point, showing positive stage `n ≥ 1` is needed for
nontrivial `π_2` (`\label{prop:sct-cbs-ground}`). -/
theorem sharpness_buStage_zero :
    Subsingleton (π_ 2 (buStage 0) (buStageBase 0)) ∧
      ¬ Nonempty (Additive (π_ 2 (buStage 0) (buStageBase 0)) ≃+ ℤ) := by
  have hSub0 : Subsingleton (buStage 0) := ⟨fun V W ↦ Subtype.ext <| Submodule.ext fun v ↦ by
    have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩
  have hSubPi : Subsingleton (π_ 2 (buStage 0) (buStageBase 0)) :=
    ⟨Quotient.ind₂ fun F G ↦ congrArg Quotient.mk'' (GenLoop.ext F G fun _ ↦ Subsingleton.elim _ _)⟩
  refine ⟨hSubPi, fun ⟨e⟩ ↦ ?_⟩
  have h01 : (0 : ℤ) = 1 := by
    simpa only [map_zero, AddEquiv.apply_symm_apply] using
      congrArg e (Subsingleton.elim (0 : Additive _) (e.symm 1))
  omega

end TrueComplexBU

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
