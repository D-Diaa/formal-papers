module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

import PaperLib.Combinatorics.Ramsey.Canonical
import Mathlib.Data.Nat.Nth

/-!
# Carlson–Hindman–Strauss Discrete Image Theorem

This module proves the **Carlson–Hindman–Strauss theorem** on discrete images of finite subsets in
Hausdorff topological spaces, together with its subtype and countable infinite type specializations,
a non-Hausdorff $T_1$ sharpness witness (`CofiniteTopology ℕ`), and concrete positive and
necessity witnesses on $\mathbb{R}$.

For every $n \in \mathbb{N}$, infinite $N \subseteq \mathbb{N}$, and
$f \colon \mathrm{Finset}\,\mathbb{N} \to X$ into a Hausdorff ($T_2$) space $X$, there exists an
infinite $A \subseteq N$ with $f([A]^n)$ discrete (`IsDiscrete` / `DiscreteTopology`). The proof
inducts strongly on $n$ via `Finset.exists_infinite_isCanonicalOn`: when $I \neq \mathrm{univ}$,
spacing $M' = \{m_{n(i+1)}\}$ pads $[M']^{|I|}$ into $M$ to apply induction; when
$I = \mathrm{univ}$, $T_2$ separation and Infinite Ramsey make tail limit sets $L(r, T)$
subsingletons, diagonalization stabilizes $L(r, T) = L(r, M_\omega)$, overlap-pattern Ramsey
avoidance yields $M^* \subseteq M_\omega$ with $f(s) \notin L(r, M_\omega)$, and an inductive
extraction produces $A \subseteq M^*$ with isolating open neighborhoods.

## Main declarations

- `TopologicalSpace.exists_infinite_isDiscrete_image_finset`,
  `TopologicalSpace.exists_infinite_discreteTopology_image_finset`,
  `TopologicalSpace.exists_infinite_isDiscrete_image_subtype`,
  `TopologicalSpace.exists_infinite_discreteTopology_image_subtype`,
  `TopologicalSpace.exists_infinite_isDiscrete_image_subtype_card`
- `TopologicalSpace.exists_infinite_isDiscrete_image_of_countable`,
  `TopologicalSpace.exists_infinite_discreteTopology_image_of_countable`,
  `TopologicalSpace.exists_infinite_isDiscrete_image_set_of_countable`
- `TopologicalSpace.finite_of_isDiscrete_cofiniteNat`,
  `TopologicalSpace.not_t2Space_cofiniteNat`,
  `TopologicalSpace.not_isDiscrete_cofiniteNat_singleton`,
  `TopologicalSpace.exists_t1Space_not_t2Space_no_infinite_isDiscrete`
- `TopologicalSpace.not_isDiscrete_inv_succ_pair_univ`,
  `TopologicalSpace.isDiscrete_inv_succ_pair_pow_two_sub_one`,
  `TopologicalSpace.isDiscrete_inv_succ_max_pair_univ`
-/

open Filter Set Topology

namespace TopologicalSpace

section Helpers

/-! ### 1. Combinatorial Padding Helpers for `I ≠ Finset.univ` -/

private lemma card_image_univ_of_strictMono {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    (Finset.univ.image f).card = k :=
  (Finset.card_image_of_injective _ hf.injective).trans (by simp)

private lemma orderEmbOfFin_image_univ_apply {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f)
    (hs : (Finset.univ.image f).card = k) (i : Fin k) :
    (Finset.univ.image f).orderEmbOfFin hs i = f i :=
  congrFun (Finset.orderEmbOfFin_unique hs
    (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ j)) hf).symm i

private lemma filter_le_card_eq_image {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    ((Finset.univ.filter fun m : Fin I.card ↦
      I.orderEmbOfFin rfl m ≤ j).image (I.orderEmbOfFin rfl)) = I.filter (· ≤ j) := by
  ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨m, hm, hx⟩ ↦ ⟨hx ▸ Finset.orderEmbOfFin_mem I rfl m, hx ▸ hm⟩, fun ⟨hxI, hxj⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Set.mem_range.mp
    ((Finset.range_orderEmbOfFin I rfl).ge (Finset.mem_coe.mpr hxI))
  exact ⟨m, hxj, rfl⟩

private lemma rankPred_lt {n : ℕ} (I : Finset (Fin n)) (j : Fin n)
    (hc : 0 < (I.filter (· ≤ j)).card) : (I.filter (· ≤ j)).card - 1 < I.card := by
  have := Finset.card_le_card (Finset.filter_subset (· ≤ j) I); omega

private lemma orderEmbOfFin_card_filter_sub_one_le {n : ℕ} (I : Finset (Fin n)) (j : Fin n)
    (hc : 0 < (I.filter (· ≤ j)).card) :
    I.orderEmbOfFin rfl ⟨(I.filter (· ≤ j)).card - 1, rankPred_lt I j hc⟩ ≤ j := by
  by_contra! hj
  let S := Finset.univ.filter fun m : Fin I.card ↦ I.orderEmbOfFin rfl m ≤ j
  have hScard : S.card = (I.filter (· ≤ j)).card := by
    rw [← filter_le_card_eq_image I j,
      Finset.card_image_of_injective _ (I.orderEmbOfFin rfl).injective]
  have hSle : S.card ≤ (Finset.range ((I.filter (· ≤ j)).card - 1)).card :=
    Finset.card_le_card_of_injOn Fin.val (fun m hm ↦ Finset.mem_range.mpr
      ((I.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp ((Finset.mem_filter.mp hm).2.trans_lt hj)))
      (fun _ _ _ _ h ↦ Fin.ext h)
  rw [hScard, Finset.card_range] at hSle; omega

private lemma card_filter_orderEmbOfFin_le {n : ℕ} (I : Finset (Fin n)) (m : Fin I.card) :
    (I.filter (· ≤ I.orderEmbOfFin rfl m)).card = m.1 + 1 := by
  rw [← filter_le_card_eq_image I (I.orderEmbOfFin rfl m),
    Finset.card_image_of_injective _ (I.orderEmbOfFin rfl).injective]
  have heq : (Finset.univ.filter fun r : Fin I.card ↦
      I.orderEmbOfFin rfl r ≤ I.orderEmbOfFin rfl m) =
      (Finset.univ.filter fun r : Fin I.card ↦ r.1 < m.1 + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      (I.orderEmbOfFin rfl).strictMono.le_iff_le]
    exact ⟨Nat.lt_succ_of_le, Nat.le_of_lt_succ⟩
  have himg : (Finset.univ.filter fun r : Fin I.card ↦ r.1 < m.1 + 1).image Fin.val =
      Finset.range (m.1 + 1) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx m.2⟩, hx, rfl⟩⟩
  conv_rhs =>
    rw [← Finset.card_range (m.1 + 1), ← himg, Finset.card_image_of_injective _ Fin.val_injective]
  rw [heq]

private lemma exists_canonical_factor {n : ℕ} (hn : 0 < n) {M : Set ℕ} (hM : M.Infinite)
    (I : Finset (Fin n)) {X : Type*} (f : Finset ℕ → X) (hcan : Finset.IsCanonicalOn n f M I) :
    ∃ (M' : Set ℕ) (g : Finset ℕ → X), M' ⊆ M ∧ M'.Infinite ∧
      ∀ A ⊆ M', f '' {s : Finset ℕ | (s : Set ℕ) ⊆ A ∧ s.card = n} ⊆
        g '' {t : Finset ℕ | (t : Set ℕ) ⊆ A ∧ t.card = I.card} := by
  classical
  let e := Nat.nth (· ∈ M); have he := Nat.nth_strictMono hM
  let M' : Set ℕ := Set.range (fun i : ℕ ↦ e (n * (i + 1)))
  have hM'M : M' ⊆ M := by rintro _ ⟨i, rfl⟩; exact Nat.nth_mem_of_infinite hM _
  have hM'inf : M'.Infinite := Set.infinite_range_of_injective
    (show StrictMono (fun i ↦ e (n * (i + 1))) from fun _ _ _ ↦ he (by nlinarith)).injective
  let idxOf (t : Finset ℕ) (htc : t.card = I.card) (htM : (t : Set ℕ) ⊆ M')
      (r : Fin I.card) : ℕ := (htM (Finset.orderEmbOfFin_mem t htc r)).choose
  have hidxOf_spec : ∀ t htc htM r, e (n * (idxOf t htc htM r + 1)) = t.orderEmbOfFin htc r :=
    fun t htc htM r ↦ (htM (Finset.orderEmbOfFin_mem t htc r)).choose_spec
  let padMap (t : Finset ℕ) (htc : t.card = I.card) (htM : (t : Set ℕ) ⊆ M') (j : Fin n) : ℕ :=
    if hc : (I.filter (· ≤ j)).card = 0 then e j.1
    else
      let r : Fin I.card := ⟨(I.filter (· ≤ j)).card - 1, rankPred_lt I j (Nat.pos_of_ne_zero hc)⟩
      e (n * (idxOf t htc htM r + 1) + (j.1 - (I.orderEmbOfFin rfl r).1))
  let pad (t : Finset ℕ) : Finset ℕ :=
    if ht : t.card = I.card ∧ (t : Set ℕ) ⊆ M' then Finset.univ.image (padMap t ht.1 ht.2) else ∅
  refine ⟨M', fun t ↦ f (pad t), hM'M, hM'inf, fun A hAM' ↦ ?_⟩
  rintro _ ⟨s, ⟨hsA, hsc⟩, rfl⟩
  let t := I.image (s.orderEmbOfFin hsc)
  have htc : t.card = I.card := Finset.card_image_of_injective I (s.orderEmbOfFin hsc).injective
  have htA : (t : Set ℕ) ⊆ A := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
    exact hsA (Finset.orderEmbOfFin_mem s hsc i)
  have htM : (t : Set ℕ) ⊆ M' := htA.trans hAM'
  have ha_mono : StrictMono (idxOf t htc htM) := fun r₁ r₂ hr ↦ by
    have hlt : e (n * (idxOf t htc htM r₁ + 1)) < e (n * (idxOf t htc htM r₂ + 1)) := by
      rw [hidxOf_spec, hidxOf_spec]; exact (t.orderEmbOfFin htc).strictMono hr
    have := he.lt_iff_lt.mp hlt; nlinarith
  have hw_mono : StrictMono (padMap t htc htM) := fun j₁ j₂ hj ↦ by
    have hc_le : (I.filter (· ≤ j₁)).card ≤ (I.filter (· ≤ j₂)).card := Finset.card_le_card
      fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        le_trans (Finset.mem_filter.mp hx).2 hj.le⟩
    dsimp only [padMap]
    by_cases h1 : (I.filter (· ≤ j₁)).card = 0 <;>
      by_cases h2 : (I.filter (· ≤ j₂)).card = 0 <;> simp only [h1, h2, ↓reduceDIte]
    · exact he hj
    · have hmul : n ≤ n * (idxOf t htc htM
          ⟨(I.filter (· ≤ j₂)).card - 1, rankPred_lt I j₂ (Nat.pos_of_ne_zero h2)⟩ + 1) :=
        Nat.le_mul_of_pos_right n (Nat.succ_pos _)
      have : j₁.1 < n := j₁.2; exact he (by omega)
    · omega
    · refine he ?_
      rcases eq_or_lt_of_le hc_le with heq | hlt
      · have hle1 := orderEmbOfFin_card_filter_sub_one_le I j₁ (Nat.pos_of_ne_zero h1)
        have hr_eq : (⟨(I.filter (· ≤ j₁)).card - 1,
            rankPred_lt I j₁ (Nat.pos_of_ne_zero h1)⟩ : Fin I.card) =
            ⟨(I.filter (· ≤ j₂)).card - 1, rankPred_lt I j₂ (Nat.pos_of_ne_zero h2)⟩ := by
          ext; exact congrArg (· - 1) heq
        rw [← hr_eq]; have : j₁.1 < j₂.1 := hj; omega
      · have ha_le := ha_mono (show (⟨(I.filter (· ≤ j₁)).card - 1,
            rankPred_lt I j₁ (Nat.pos_of_ne_zero h1)⟩ : Fin I.card) <
            ⟨(I.filter (· ≤ j₂)).card - 1, rankPred_lt I j₂ (Nat.pos_of_ne_zero h2)⟩ from by
          change (I.filter (· ≤ j₁)).card - 1 < (I.filter (· ≤ j₂)).card - 1; omega)
        have : j₁.1 - (I.orderEmbOfFin rfl ⟨(I.filter (· ≤ j₁)).card - 1,
            rankPred_lt I j₁ (Nat.pos_of_ne_zero h1)⟩).1 < n := by have := j₁.2; omega
        nlinarith
  have hpad : pad t = Finset.univ.image (padMap t htc htM) := by simp [pad, htc, htM]
  have hpc : (pad t).card = n := by rw [hpad]; exact card_image_univ_of_strictMono hw_mono
  have hpM : (pad t : Set ℕ) ⊆ M := fun _ hx ↦ by
    rw [hpad, Finset.coe_image, Set.mem_image] at hx; rcases hx with ⟨j, -, rfl⟩
    dsimp only [padMap]; split_ifs <;> exact Nat.nth_mem_of_infinite hM _
  refine ⟨t, ⟨htA, htc⟩, ((hcan.apply_eq_iff hsc hpc (hsA.trans (hAM'.trans hM'M)) hpM).mpr
    fun i hi ↦ ?_).symm⟩
  obtain ⟨m, hm⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin I rfl).ge (Finset.mem_coe.mpr hi))
  have hpw : (pad t).orderEmbOfFin hpc = padMap t htc htM :=
    (Finset.orderEmbOfFin_unique hpc (fun j ↦ by
      rw [hpad]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)) hw_mono).symm
  have ht_eq : t.orderEmbOfFin htc =
      (fun r : Fin I.card ↦ s.orderEmbOfFin hsc (I.orderEmbOfFin rfl r)) :=
    (Finset.orderEmbOfFin_unique htc (fun r ↦ Finset.mem_image_of_mem _
      (Finset.orderEmbOfFin_mem I rfl r))
      ((s.orderEmbOfFin hsc).strictMono.comp (I.orderEmbOfFin rfl).strictMono)).symm
  rw [← hm, hpw]; dsimp only [padMap]; have hcm := card_filter_orderEmbOfFin_le I m
  simp only [show (I.filter (· ≤ I.orderEmbOfFin rfl m)).card ≠ 0 by omega, ↓reduceDIte]
  have hr_eq : (⟨(I.filter (· ≤ I.orderEmbOfFin rfl m)).card - 1,
      rankPred_lt I (I.orderEmbOfFin rfl m) (by omega)⟩ : Fin I.card) =
      m := by ext; dsimp; omega
  simp only [hr_eq, Nat.sub_self, Nat.add_zero]; rw [hidxOf_spec t htc htM m, ht_eq]

/-! ### 2. Tail Limit Sets, Diagonal Stabilization, and Pattern Avoidance -/

private def extSet {X : Type*} (n : ℕ) (f : Finset ℕ → X) (r : Finset ℕ) (T : Set ℕ) : Set X :=
  f '' {s : Finset ℕ | ∃ u : Finset ℕ, u.card = n - r.card ∧
    (u : Set ℕ) ⊆ T ∧ (∀ a ∈ r, ∀ b ∈ u, a < b) ∧ s = r ∪ u}

private def limitSet {X : Type*} [TopologicalSpace X] (n : ℕ) (f : Finset ℕ → X)
    (r : Finset ℕ) (T : Set ℕ) : Set X :=
  {x : X | ∀ T' ⊆ T, T'.Infinite → x ∈ closure (extSet n f r T')}

private lemma extSet_mono {X : Type*} (n : ℕ) (f : Finset ℕ → X) (r : Finset ℕ)
    {T₁ T₂ : Set ℕ} (h : T₁ ⊆ T₂) : extSet n f r T₁ ⊆ extSet n f r T₂ :=
  Set.image_mono fun _ ⟨u, hc, huT, hlt, hs⟩ ↦ ⟨u, hc, huT.trans h, hlt, hs⟩

private lemma limitSet_sdiff_finite {X : Type*} [TopologicalSpace X] (n : ℕ) (f : Finset ℕ → X)
    (r : Finset ℕ) {T F : Set ℕ} (hF : F.Finite) :
    limitSet n f r (T \ F) = limitSet n f r T :=
  Subset.antisymm (fun _ hx T' hT' hT'inf ↦ closure_mono (extSet_mono n f r Set.sdiff_subset)
    (hx (T' \ F) (Set.sdiff_subset_sdiff_left hT') (hT'inf.sdiff hF)))
    (fun _ hx T' hT' ↦ hx T' (hT'.trans Set.sdiff_subset))

private lemma limitSet_subsingleton {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (f : Finset ℕ → X) (r : Finset ℕ) {T : Set ℕ} (hT : T.Infinite) :
    (limitSet n f r T).Subsingleton := by
  classical
  intro x hx y hy; by_contra hxy
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
  let c : Finset ℕ → Fin 3 := fun u ↦ if f (r ∪ u) ∈ U then 0 else if f (r ∪ u) ∈ V then 1 else 2
  obtain ⟨T', hT'sub, hT'inf, hcan⟩ := Finset.exists_infinite_isCanonicalOn_empty_of_finite_range
    (k := n - r.card) (hT.sdiff (Set.finite_Iic (r.sup id))) c (Set.toFinite (Set.range c))
  let u₀ : Finset ℕ := (Finset.range (n - r.card)).image (Nat.nth (· ∈ T'))
  have hu₀c : u₀.card = n - r.card := (Finset.card_image_of_injective _
    (Nat.nth_strictMono hT'inf).injective).trans (Finset.card_range _)
  have hu₀T' : (u₀ : Set ℕ) ⊆ T' := fun z hz ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨i, -, rfl⟩
    exact Nat.nth_mem_of_infinite hT'inf i
  have hconst : ∀ {p : X} {W : Set X}, p ∈ closure (extSet n f r T') → IsOpen W → p ∈ W →
      ∃ u : Finset ℕ, c u = c u₀ ∧ f (r ∪ u) ∈ W := by
    intro p W hp hWo hpW
    obtain ⟨_, hzW, s, ⟨u, huc, huT', -, rfl⟩, rfl⟩ := mem_closure_iff.mp hp W hWo hpW
    exact ⟨u, Finset.isCanonicalOn_empty_iff.mp hcan u u₀ huc hu₀c huT' hu₀T', hzW⟩
  have hT'T : T' ⊆ T := hT'sub.trans Set.sdiff_subset
  by_cases h0 : c u₀ = 0
  · obtain ⟨u, hcu, hzV⟩ := hconst (hy T' hT'T hT'inf) hVo hyV; have hcu' := hcu.trans h0
    by_cases hU : f (r ∪ u) ∈ U; · exact hUV.le_bot ⟨hU, hzV⟩
    · by_cases hV : f (r ∪ u) ∈ V <;> simp [c, hU, hV] at hcu'
  · by_cases h1 : c u₀ = 1
    · obtain ⟨u, hcu, hzU⟩ := hconst (hx T' hT'T hT'inf) hUo hxU; have hcu' := hcu.trans h1
      by_cases hU : f (r ∪ u) ∈ U; · simp [c, hU] at hcu'
      · by_cases hV : f (r ∪ u) ∈ V <;> [exact hUV.le_bot ⟨hzU, hV⟩; simp [c, hU, hV] at hcu']
    · have h2 : c u₀ = 2 := by have := (c u₀).isLt; ext; omega
      obtain ⟨u, hcu, hzU⟩ := hconst (hx T' hT'T hT'inf) hUo hxU
      have hcu' := hcu.trans h2; simp [c, hzU] at hcu'

private lemma exists_stabilizing_infinite_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (f : Finset ℕ → X) (r : Finset ℕ) {T : Set ℕ} (hT : T.Infinite) :
    ∃ T₁ ⊆ T, T₁.Infinite ∧ ∀ T' ⊆ T₁, T'.Infinite → limitSet n f r T' = limitSet n f r T₁ := by
  by_cases h : ∃ T₁ ⊆ T, T₁.Infinite ∧ (limitSet n f r T₁).Nonempty
  · obtain ⟨T₁, hT₁T, hT₁inf, x, hx⟩ := h
    exact ⟨T₁, hT₁T, hT₁inf, fun T' hT' hT'inf ↦ (limitSet_subsingleton n f r hT'inf
      ).eq_singleton_of_mem (fun T'' hT'' hT''inf ↦ hx T'' (hT''.trans hT') hT''inf) ▸
      ((limitSet_subsingleton n f r hT₁inf).eq_singleton_of_mem hx).symm⟩
  · push Not at h; exact ⟨T, Subset.rfl, hT, fun T' hT' hi ↦ by rw [h T' hT' hi, h T Subset.rfl hT]⟩

private lemma exists_infinite_stabilizing_pseudointersection {X : Type*} [TopologicalSpace X]
    [T2Space X] (n : ℕ) (f : Finset ℕ → X) {M : Set ℕ} (hM : M.Infinite) :
    ∃ Mω ⊆ M, Mω.Infinite ∧
      ∀ (r : Finset ℕ) (T : Set ℕ), T ⊆ Mω → T.Infinite → limitSet n f r T = limitSet n f r Mω := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Finset ℕ)
  let S := {p : Set ℕ × ℕ // p.1 ⊆ M ∧ p.1.Infinite ∧ p.2 ∈ p.1}
  have init_ex := exists_stabilizing_infinite_subset n f (enum 0) hM
  let seq : ℕ → S := Nat.rec ⟨(init_ex.choose, Nat.nth (· ∈ init_ex.choose) 0),
    init_ex.choose_spec.1, init_ex.choose_spec.2.1,
    Nat.nth_mem_of_infinite init_ex.choose_spec.2.1 0⟩ fun k p ↦
      let h := exists_stabilizing_infinite_subset n f (enum (k + 1))
        (p.2.2.1.sdiff (Set.finite_Iic p.1.2))
      ⟨(h.choose, Nat.nth (· ∈ h.choose) 0), h.choose_spec.1.trans (Set.sdiff_subset.trans p.2.1),
        h.choose_spec.2.1, Nat.nth_mem_of_infinite h.choose_spec.2.1 0⟩
  have hstep_sub : ∀ k : ℕ, (seq (k + 1)).1.1 ⊆ (seq k).1.1 \ Set.Iic (seq k).1.2 := fun k ↦
    (exists_stabilizing_infinite_subset n f (enum (k + 1))
      ((seq k).2.2.1.sdiff (Set.finite_Iic (seq k).1.2))).choose_spec.1
  have hstep_stab : ∀ k : ℕ, ∀ T' ⊆ (seq k).1.1, T'.Infinite →
      limitSet n f (enum k) T' = limitSet n f (enum k) (seq k).1.1 := fun k ↦ by
    cases k with
    | zero => exact init_ex.choose_spec.2.2
    | succ k => exact (exists_stabilizing_infinite_subset n f (enum (k + 1))
        ((seq k).2.2.1.sdiff (Set.finite_Iic (seq k).1.2))).choose_spec.2.2
  have hmono_T : ∀ {k j : ℕ}, k ≤ j → (seq j).1.1 ⊆ (seq k).1.1 := fun {k j} hkj ↦ by
    induction hkj with
    | refl => exact Subset.rfl
    | step _ ih => exact (hstep_sub _).trans (Set.sdiff_subset.trans ih)
  let a : ℕ → ℕ := fun k ↦ (seq k).1.2
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun k ↦
    not_le.mp (hstep_sub k (seq (k + 1)).2.2.2).2
  refine ⟨Set.range a, fun _ ⟨k, hk⟩ ↦ hk ▸ (seq k).2.1 (seq k).2.2.2,
    Set.infinite_range_of_injective ha_mono.injective, fun r T hTMω hTinf ↦ ?_⟩
  obtain ⟨k, rfl⟩ := henum r
  let F : Set ℕ := a '' (Finset.range k : Set ℕ)
  have hFfin : F.Finite := (Finset.finite_toSet _).image a
  have hsub_seq : ∀ {S₀ : Set ℕ}, S₀ ⊆ Set.range a → S₀ \ F ⊆ (seq k).1.1 :=
    fun hS₀ x ⟨hx, hxF⟩ ↦ by
      obtain ⟨j, rfl⟩ := hS₀ hx
      have hkj : k ≤ j := by
        by_contra! hjk; exact hxF ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hjk), rfl⟩
      exact hmono_T hkj (seq j).2.2.2
  rw [← limitSet_sdiff_finite n f (enum k) hFfin (T := T),
    ← limitSet_sdiff_finite n f (enum k) hFfin (T := Set.range a),
    hstep_stab k (T \ F) (hsub_seq hTMω) (hTinf.sdiff hFfin),
    hstep_stab k (Set.range a \ F) (hsub_seq Subset.rfl)
      ((Set.infinite_range_of_injective ha_mono.injective).sdiff hFfin)]

private lemma notMem_limitSet_of_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (f : Finset ℕ → X) {M Mω : Set ℕ} (hMωM : Mω ⊆ M) (hMω_inf : Mω.Infinite)
    (hinj : ∀ s t : Finset ℕ, s.card = n → t.card = n →
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M → (f s = f t ↔ s = t)) :
    ∃ Mstar ⊆ Mω, Mstar.Infinite ∧
      ∀ (s r : Finset ℕ), (s : Set ℕ) ⊆ Mstar → s.card = n →
        (r : Set ℕ) ⊆ Mstar → r.card < n → f s ∉ limitSet n f r Mω := by
  classical
  let P := Σ m : Fin (2 * n), {p : Finset (Fin m.1) × Finset (Fin m.1) //
    p.1.card = n ∧ p.2.card < n}
  have hsingle : ∀ (p : P) (T : Set ℕ), T ⊆ Mω → T.Infinite →
      ∃ T' ⊆ T, T'.Infinite ∧ ∀ (u : Finset ℕ) (hu : u.card = p.1.1), (u : Set ℕ) ⊆ T' →
        f (p.2.1.1.image (u.orderEmbOfFin hu)) ∉
          limitSet n f (p.2.1.2.image (u.orderEmbOfFin hu)) Mω := by
    rintro ⟨⟨m, _⟩, ⟨σ, τ⟩, hσ, hτ⟩ T hTMω hTinf; dsimp only at hσ hτ
    let c : Finset ℕ → Bool := fun u ↦ if hu : u.card = m then
      decide (f (σ.image (u.orderEmbOfFin hu)) ∈ limitSet n f (τ.image (u.orderEmbOfFin hu)) Mω)
      else false
    obtain ⟨T', hT'T, hT'inf, hcan⟩ := Finset.exists_infinite_isCanonicalOn_empty_of_finite_range
      (k := m) hTinf c (Set.toFinite (Set.range c))
    refine ⟨T', hT'T, hT'inf, fun u hu huT' ↦ ?_⟩
    suffices h : c u = false by simpa [c, hu] using h
    by_contra hnot; have htrue := Bool.eq_true_of_not_eq_false hnot
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter σ τ
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := σ) (s₂ := τ)); omega :
      0 < (σ \ τ).card)
    have hi₀σ := (Finset.mem_sdiff.mp hi₀).1; have hi₀τ := (Finset.mem_sdiff.mp hi₀).2
    let e := Nat.nth (· ∈ T'); have he := Nat.nth_strictMono hT'inf
    let g₁ : Fin m → ℕ := fun j ↦ if j.1 ≤ i₀.1 then e j.1 else e (j.1 + 1)
    let g₂ : Fin m → ℕ := fun j ↦ if j.1 < i₀.1 then e j.1 else e (j.1 + 1)
    have hg₁ : StrictMono g₁ := fun _ _ _ ↦ by dsimp [g₁]; split_ifs <;> exact he (by omega)
    have hg₂ : StrictMono g₂ := fun _ _ _ ↦ by dsimp [g₂]; split_ifs <;> exact he (by omega)
    let u₁ := Finset.univ.image g₁; let u₂ := Finset.univ.image g₂
    have hu₁ := card_image_univ_of_strictMono hg₁; have hu₂ := card_image_univ_of_strictMono hg₂
    have hu₁T' : (u₁ : Set ℕ) ⊆ T' := fun _ hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨_, -, rfl⟩
      dsimp [g₁]; split_ifs <;> exact Nat.nth_mem_of_infinite hT'inf _
    have hu₂T' : (u₂ : Set ℕ) ⊆ T' := fun _ hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨_, -, rfl⟩
      dsimp [g₂]; split_ifs <;> exact Nat.nth_mem_of_infinite hT'inf _
    have hc₁ := (Finset.isCanonicalOn_empty_iff.mp hcan u₁ u hu₁ hu hu₁T' huT').trans htrue
    have hc₂ := (Finset.isCanonicalOn_empty_iff.mp hcan u₂ u hu₂ hu hu₂T' huT').trans htrue
    have hτ_eq : τ.image g₁ = τ.image g₂ := Finset.image_congr fun j hj ↦ by
      have hji : j.1 ≠ i₀.1 := Fin.val_ne_of_ne (fun h ↦ hi₀τ (h ▸ hj))
      dsimp [g₁, g₂]; split_ifs <;> first | rfl | omega
    have hs₁lim : f (σ.image g₁) ∈ limitSet n f (τ.image g₁) Mω := by
      obtain ⟨_, h⟩ := by simpa [c] using hc₁
      rwa [funext (orderEmbOfFin_image_univ_apply hg₁ hu₁)] at h
    have hs₂lim : f (σ.image g₂) ∈ limitSet n f (τ.image g₁) Mω := by
      obtain ⟨_, h⟩ := by simpa [c] using hc₂
      rwa [funext (orderEmbOfFin_image_univ_apply hg₂ hu₂), ← hτ_eq] at h
    have hs_eq := (hinj (σ.image g₁) (σ.image g₂)
      ((Finset.card_image_of_injective _ hg₁.injective).trans hσ)
      ((Finset.card_image_of_injective _ hg₂.injective).trans hσ)
      (fun _ hx ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, -, rfl⟩
        exact hMωM (hTMω (hT'T (hu₁T' (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
      (fun _ hx ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, -, rfl⟩
        exact hMωM (hTMω (hT'T (hu₂T' (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))).mp
      ((limitSet_subsingleton n f (τ.image g₁) hMω_inf) hs₁lim hs₂lim)
    have hmem₁ : e i₀.1 ∈ σ.image g₁ := Finset.mem_image.mpr ⟨i₀, hi₀σ, by simp [g₁]⟩
    rw [hs_eq] at hmem₁; rcases Finset.mem_image.mp hmem₁ with ⟨j, -, hj⟩
    dsimp [g₂] at hj; split_ifs at hj with hjlt
    · exact (he.injective hj ▸ hjlt).false
    · have := he.injective hj; omega
  have hall : ∀ (S : Finset P) (T : Set ℕ), T ⊆ Mω → T.Infinite →
      ∃ T' ⊆ T, T'.Infinite ∧ ∀ p ∈ S, ∀ (u : Finset ℕ) (hu : u.card = p.1.1), (u : Set ℕ) ⊆ T' →
        f (p.2.1.1.image (u.orderEmbOfFin hu)) ∉
          limitSet n f (p.2.1.2.image (u.orderEmbOfFin hu)) Mω := fun S ↦ by
    induction S using Finset.induction with
    | empty => intro T _ hT; exact ⟨T, Subset.rfl, hT, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert p S' _ ih =>
      intro T hTMω hTinf
      obtain ⟨T₁, hT₁T, hT₁inf, hS'⟩ := ih T hTMω hTinf
      obtain ⟨T₂, hT₂T₁, hT₂inf, hp₂⟩ := hsingle p T₁ (hT₁T.trans hTMω) hT₁inf
      refine ⟨T₂, hT₂T₁.trans hT₁T, hT₂inf, fun q hq u hu huT₂ ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS'
      exacts [hp₂ u hu huT₂, hS' q hqS' u hu (huT₂.trans hT₂T₁)]
  obtain ⟨Mstar, hMstarMω, hMstar_inf, hMstar⟩ := hall Finset.univ Mω Subset.rfl hMω_inf
  refine ⟨Mstar, hMstarMω, hMstar_inf, fun s r hsM hs hrM hr ↦ ?_⟩
  let u := s ∪ r
  have hum : u.card < 2 * n := by
    have hle : u.card ≤ s.card + r.card := Finset.card_union_le s r; omega
  let σ := Finset.univ.filter fun i : Fin u.card ↦ u.orderEmbOfFin rfl i ∈ s
  let τ := Finset.univ.filter fun i : Fin u.card ↦ u.orderEmbOfFin rfl i ∈ r
  have h_im : ∀ t ⊆ u, (Finset.univ.filter fun i : Fin u.card ↦ u.orderEmbOfFin rfl i ∈ t).image
      (u.orderEmbOfFin rfl) = t := fun t htu ↦ by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hi, hx⟩ ↦ hx ▸ hi, fun hxt ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Set.mem_range.mp
      ((Finset.range_orderEmbOfFin u rfl).ge (Finset.mem_coe.mpr (htu hxt)))
    exact ⟨i, hxt, rfl⟩
  have hσ_im := h_im s Finset.subset_union_left; have hτ_im := h_im r Finset.subset_union_right
  have hσc : σ.card = n := by
    rw [← Finset.card_image_of_injective _ (u.orderEmbOfFin rfl).injective, hσ_im, hs]
  have hτc : τ.card < n := by
    rw [← Finset.card_image_of_injective _ (u.orderEmbOfFin rfl).injective, hτ_im]; exact hr
  have hp := hMstar ⟨⟨u.card, hum⟩, ⟨(σ, τ), hσc, hτc⟩⟩ (Finset.mem_univ _) u rfl
    (Finset.coe_union s r ▸ Set.union_subset hsM hrM)
  rwa [hσ_im, hτ_im] at hp

/-! ### 3. Inductive Extraction of the Discrete-Image Subset `A` -/

private lemma exists_infinite_subset_and_open_avoiding {X : Type*} [TopologicalSpace X]
    (n : ℕ) (f : Finset ℕ → X) {Mω Mstar : Set ℕ} (hMstarMω : Mstar ⊆ Mω)
    (hstab : ∀ (r : Finset ℕ) (T : Set ℕ), T ⊆ Mω → T.Infinite →
      limitSet n f r T = limitSet n f r Mω)
    (havoid : ∀ (s r : Finset ℕ), (s : Set ℕ) ⊆ Mstar → s.card = n →
      (r : Set ℕ) ⊆ Mstar → r.card < n → f s ∉ limitSet n f r Mω)
    (Pairs : Finset (Finset ℕ × Finset ℕ))
    (hPairs : ∀ p ∈ Pairs, (p.1 : Set ℕ) ⊆ Mstar ∧ p.1.card = n ∧
      (p.2 : Set ℕ) ⊆ Mstar ∧ p.2.card < n)
    {T : Set ℕ} (hTM : T ⊆ Mstar) (hTinf : T.Infinite) :
    ∃ T' ⊆ T, T'.Infinite ∧ ∃ V : Finset ℕ × Finset ℕ → Set X,
      ∀ p ∈ Pairs, IsOpen (V p) ∧ f p.1 ∈ V p ∧ Disjoint (V p) (extSet n f p.2 T') := by
  classical
  induction Pairs using Finset.induction generalizing T with
  | empty =>
    exact ⟨T, Subset.rfl, hTinf, fun _ ↦ Set.univ, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert p Pairs' hp ih =>
    obtain ⟨T₁, hT₁T, hT₁inf, V₁, hV₁⟩ :=
      ih (fun q hq ↦ hPairs q (Finset.mem_insert_of_mem hq)) hTM hTinf
    obtain ⟨hp1M, hp1c, hp2M, hp2c⟩ := hPairs p (Finset.mem_insert_self _ _)
    have hnot : f p.1 ∉ limitSet n f p.2 T₁ := by
      rw [hstab p.2 T₁ (hT₁T.trans (hTM.trans hMstarMω)) hT₁inf]
      exact havoid p.1 p.2 hp1M hp1c hp2M hp2c
    dsimp only [limitSet, Set.mem_ofPred_eq] at hnot; push Not at hnot
    obtain ⟨T₂, hT₂T₁, hT₂inf, hfnot⟩ := hnot
    refine ⟨T₂, hT₂T₁.trans hT₁T, hT₂inf, Function.update V₁ p (closure (extSet n f p.2 T₂))ᶜ,
      fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · rw [Function.update_self]
      exact ⟨isClosed_closure.isOpen_compl, hfnot,
        Set.disjoint_compl_left_iff_subset.mpr subset_closure⟩
    · rw [Function.update_of_ne (fun h ↦ hp (by subst h; exact hq'))]
      obtain ⟨ho, hm, hd⟩ := hV₁ q hq'
      exact ⟨ho, hm, hd.mono_right (extSet_mono n f q.2 hT₂T₁)⟩

private def AvoidInv {X : Type*} [TopologicalSpace X] (n : ℕ) (f : Finset ℕ → X)
    (Mstar : Set ℕ) (F : Finset ℕ) (T : Set ℕ) (U : Finset ℕ → Set X) : Prop :=
  (F : Set ℕ) ⊆ Mstar ∧ T ⊆ Mstar ∧ T.Infinite ∧ (∀ x ∈ F, ∀ y ∈ T, x < y) ∧
    ∀ s ∈ F.powersetCard n, IsOpen (U s) ∧ f s ∈ U s ∧
      (∀ s' ∈ F.powersetCard n, s' ≠ s → f s' ∉ U s) ∧
      (∀ r ∈ F.powerset, r.card < n → Disjoint (U s) (extSet n f r T))

private lemma exists_next_avoidInv {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (f : Finset ℕ → X) {M Mω Mstar : Set ℕ} (hMωM : Mω ⊆ M) (hMstarMω : Mstar ⊆ Mω)
    (hinj : ∀ s t : Finset ℕ, s.card = n → t.card = n →
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M → (f s = f t ↔ s = t))
    (hstab : ∀ (r : Finset ℕ) (T : Set ℕ), T ⊆ Mω → T.Infinite →
      limitSet n f r T = limitSet n f r Mω)
    (havoid : ∀ (s r : Finset ℕ), (s : Set ℕ) ⊆ Mstar → s.card = n →
      (r : Set ℕ) ⊆ Mstar → r.card < n → f s ∉ limitSet n f r Mω)
    {F : Finset ℕ} {T : Set ℕ} {U : Finset ℕ → Set X} (hinv : AvoidInv n f Mstar F T U) :
    let a := Nat.nth (· ∈ T) 0
    ∃ (T' : Set ℕ) (U' : Finset ℕ → Set X),
      T' ⊆ T \ Set.Iic a ∧ AvoidInv n f Mstar (insert a F) T' U' := by
  classical
  obtain ⟨hFM, hTM, hTinf, hFT, hU⟩ := hinv
  let a := Nat.nth (· ∈ T) 0; have haT : a ∈ T := Nat.nth_mem_of_infinite hTinf 0
  let F' := insert a F
  have hF'M : (F' : Set ℕ) ⊆ Mstar := Finset.coe_insert a F ▸ Set.insert_subset (hTM haT) hFM
  let NewS := (F'.powersetCard n).filter (fun s ↦ ¬ s ⊆ F)
  let SmallR := F'.powerset.filter (fun r ↦ r.card < n)
  have hPairs : ∀ p ∈ NewS ×ˢ SmallR, (p.1 : Set ℕ) ⊆ Mstar ∧ p.1.card = n ∧
      (p.2 : Set ℕ) ⊆ Mstar ∧ p.2.card < n := by
    rintro ⟨s, r⟩ hp; rcases Finset.mem_product.mp hp with ⟨hs, hr⟩
    have hs' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
    have hr' := Finset.mem_filter.mp hr
    exact ⟨(Finset.coe_subset.mpr hs'.1).trans hF'M, hs'.2,
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hr'.1)).trans hF'M, hr'.2⟩
  obtain ⟨T', hT'Ta, hT'inf, V, hV⟩ := exists_infinite_subset_and_open_avoiding
    n f hMstarMω hstab havoid (NewS ×ˢ SmallR) hPairs (Set.sdiff_subset.trans hTM)
    (hTinf.sdiff (Set.finite_Iic _))
  let U' : Finset ℕ → Set X := fun s ↦ if s ∈ NewS then
    (f '' ((F'.powersetCard n).erase s : Set (Finset ℕ)))ᶜ ∩ ⋂ r ∈ SmallR, V (s, r) else U s
  refine ⟨T', U', hT'Ta, hF'M, hT'Ta.trans (Set.sdiff_subset.trans hTM), hT'inf,
    fun x hx y hy ↦ ?_, fun s hs ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxF
    exacts [not_le.mp (hT'Ta hy).2, hFT x hxF y (hT'Ta hy).1]
  · have hs' := Finset.mem_powersetCard.mp hs
    by_cases hsNew : s ∈ NewS
    · simp only [U', hsNew, ↓reduceIte]
      have hopen : IsOpen ((f '' ((F'.powersetCard n).erase s : Set (Finset ℕ)))ᶜ ∩
          ⋂ r ∈ SmallR, V (s, r)) :=
        IsOpen.inter ((Finset.finite_toSet _).image f).isClosed.isOpen_compl
          (isOpen_biInter_finset fun r hr ↦ (hV (s, r) (Finset.mem_product.mpr ⟨hsNew, hr⟩)).1)
      have hmem : f s ∈ (f '' ((F'.powersetCard n).erase s : Set (Finset ℕ)))ᶜ ∩
          ⋂ r ∈ SmallR, V (s, r) := by
        refine ⟨?_, Set.mem_iInter₂.mpr fun r hr ↦
          (hV (s, r) (Finset.mem_product.mpr ⟨hsNew, hr⟩)).2.1⟩
        rintro ⟨t, ht, hft⟩; have ht' := Finset.mem_erase.mp (Finset.mem_coe.mp ht)
        have hMsub : (F' : Set ℕ) ⊆ M := hF'M.trans (hMstarMω.trans hMωM)
        exact ht'.1 ((hinj t s (Finset.mem_powersetCard.mp ht'.2).2 hs'.2
          ((Finset.coe_subset.mpr (Finset.mem_powersetCard.mp ht'.2).1).trans hMsub)
          ((Finset.coe_subset.mpr hs'.1).trans hMsub)).mp hft)
      refine ⟨hopen, hmem, fun t ht hts hft ↦
        hft.1 ⟨t, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hts, ht⟩), rfl⟩, fun r hr hrc ↦ ?_⟩
      have hrS : r ∈ SmallR := Finset.mem_filter.mpr ⟨hr, hrc⟩
      exact (hV (s, r) (Finset.mem_product.mpr ⟨hsNew, hrS⟩)).2.2.mono_left
        (Set.inter_subset_right.trans (Set.iInter₂_subset r hrS))
    · have hsF : s ⊆ F := by by_contra hnot; exact hsNew (Finset.mem_filter.mpr ⟨hs, hnot⟩)
      simp only [U', hsNew, ↓reduceIte]
      obtain ⟨hUo, hUmem, hUne, hUdisj⟩ := hU s (Finset.mem_powersetCard.mpr ⟨hsF, hs'.2⟩)
      refine ⟨hUo, hUmem, fun t ht hts ↦ ?_, fun r hr hrc ↦ ?_⟩
      · have ht' := Finset.mem_powersetCard.mp ht
        by_cases htF : t ⊆ F
        · exact hUne t (Finset.mem_powersetCard.mpr ⟨htF, ht'.2⟩) hts
        · have hat : a ∈ t := by
            by_contra ha_not; exact htF fun x hx ↦
              (Finset.mem_insert.mp (ht'.1 hx)).resolve_left fun h ↦ ha_not (by subst h; exact hx)
          let r := t.erase a
          have hrF : r ∈ F.powerset := Finset.mem_powerset.mpr fun x hx ↦
            (Finset.mem_insert.mp (ht'.1 (Finset.mem_erase.mp hx).2)).resolve_left
              (Finset.mem_erase.mp hx).1
          have hrc' : r.card + 1 = n := (Finset.card_erase_add_one hat).trans ht'.2
          exact fun hmem ↦ Set.disjoint_left.mp (hUdisj r hrF (by omega)) hmem
            ⟨t, ⟨{a}, by rw [Finset.card_singleton]; omega, by simpa using haT,
              fun x hx y hy ↦ by rw [Finset.mem_singleton.mp hy]
                                 exact hFT x (Finset.mem_powerset.mp hrF hx) a haT,
              Finset.ext fun x ↦ by
                simp only [r, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
                by_cases hxa : x = a <;> simp [hxa, hat]⟩, rfl⟩
      · have hrF' : r ⊆ F' := Finset.mem_powerset.mp hr
        by_cases har : a ∈ r
        · let r₀ := r.erase a
          have hr₀F : r₀ ∈ F.powerset := Finset.mem_powerset.mpr fun x hx ↦
            (Finset.mem_insert.mp (hrF' (Finset.mem_erase.mp hx).2)).resolve_left
              (Finset.mem_erase.mp hx).1
          refine (hUdisj r₀ hr₀F ((Finset.card_erase_lt_of_mem har).trans hrc)).mono_right ?_
          rintro _ ⟨w, ⟨u, huc, huT', hlt, rfl⟩, rfl⟩
          refine ⟨r ∪ u, ⟨insert a u, ?_, ?_, ?_, ?_⟩, rfl⟩
          · have hau : a ∉ u := fun ha ↦
              (hT'Ta (huT' (Finset.mem_coe.mpr ha))).2 (Set.mem_Iic.mpr le_rfl)
            rw [Finset.card_insert_of_notMem hau, huc]
            have hre : r₀.card + 1 = r.card := Finset.card_erase_add_one har; omega
          · rw [Finset.coe_insert]
            exact Set.insert_subset haT (huT'.trans (hT'Ta.trans Set.sdiff_subset))
          · intro x hx y hy; rcases Finset.mem_insert.mp hy with rfl | hyu
            exacts [hFT x (Finset.mem_powerset.mp hr₀F hx) a haT,
              hlt x (Finset.mem_erase.mp hx).2 y hyu]
          · ext x; simp only [r₀, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
            by_cases hxa : x = a <;> simp [hxa, har]
        · have hrF : r ∈ F.powerset := Finset.mem_powerset.mpr fun x hx ↦
            (Finset.mem_insert.mp (hrF' hx)).resolve_left (fun hxa ↦ har (hxa ▸ hx))
          exact (hUdisj r hrF hrc).mono_right (extSet_mono n f r (hT'Ta.trans Set.sdiff_subset))

private lemma exists_infinite_isDiscrete_of_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    {n : ℕ} (hn : 0 < n) (f : Finset ℕ → X) {M : Set ℕ} (hM : M.Infinite)
    (hinj : ∀ s t : Finset ℕ, s.card = n → t.card = n →
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M → (f s = f t ↔ s = t)) :
    ∃ A ⊆ M, A.Infinite ∧ IsDiscrete (f '' {s : Finset ℕ | (s : Set ℕ) ⊆ A ∧ s.card = n}) := by
  classical
  obtain ⟨Mω, hMωM, hMω_inf, hstab⟩ := exists_infinite_stabilizing_pseudointersection n f hM
  obtain ⟨Mstar, hMstarMω, hMstar_inf, havoid⟩ :=
    notMem_limitSet_of_injective n f hMωM hMω_inf hinj
  let State := {q : Finset ℕ × Set ℕ × (Finset ℕ → Set X) // AvoidInv n f Mstar q.1 q.2.1 q.2.2}
  have hbase : AvoidInv n f Mstar ∅ Mstar (fun _ ↦ Set.univ) :=
    ⟨by simp, Subset.rfl, hMstar_inf, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, fun s hs ↦ by
      have hsc := (Finset.mem_powersetCard.mp hs).2
      have : s = ∅ := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hs).1
      subst this; simp at hsc; omega⟩
  let seq : ℕ → State := Nat.rec ⟨(∅, Mstar, fun _ ↦ Set.univ), hbase⟩ fun _ q ↦
    let h := exists_next_avoidInv n f hMωM hMstarMω hinj hstab havoid q.2
    ⟨(insert (Nat.nth (· ∈ q.1.2.1) 0) q.1.1, h.choose, h.choose_spec.choose),
      h.choose_spec.choose_spec.2⟩
  let a : ℕ → ℕ := fun k ↦ Nat.nth (· ∈ (seq k).1.2.1) 0
  have ha_mem_T : ∀ k, a k ∈ (seq k).1.2.1 := fun k ↦ Nat.nth_mem_of_infinite (seq k).2.2.2.1 0
  have hT_step : ∀ k, (seq (k + 1)).1.2.1 ⊆ (seq k).1.2.1 \ Set.Iic (a k) := fun k ↦
    (exists_next_avoidInv n f hMωM hMstarMω hinj hstab havoid (seq k).2).choose_spec.choose_spec.1
  have hT_mono : ∀ {k j : ℕ}, k ≤ j → (seq j).1.2.1 ⊆ (seq k).1.2.1 := fun {k j} hkj ↦ by
    induction hkj with
    | refl => exact Subset.rfl
    | step _ ih => exact (hT_step _).trans (Set.sdiff_subset.trans ih)
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun k ↦
    not_le.mp (hT_step k (ha_mem_T (k + 1))).2
  have ha_mem_F : ∀ {j k : ℕ}, j < k → a j ∈ (seq k).1.1 := fun {j k} hjk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with h | rfl
      exacts [Finset.mem_insert_of_mem (ih h), Finset.mem_insert_self _ _]
  refine ⟨Set.range a, fun x ⟨k, hk⟩ ↦ hk ▸ hMωM (hMstarMω ((seq k).2.2.1 (ha_mem_T k))),
    Set.infinite_range_of_injective ha_mono.injective, ?_⟩
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ ⟨s, ⟨hsA, hsc⟩, rfl⟩
  choose idx hidx using fun x : s ↦ hsA (Finset.mem_coe.mpr x.2)
  let m := (s.attach.image idx).sup id + 1
  have hsFm : s ⊆ (seq m).1.1 := fun x hx ↦ by
    have hle : idx ⟨x, hx⟩ ≤ (s.attach.image idx).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_attach s ⟨x, hx⟩))
    have hx' : a (idx ⟨x, hx⟩) = x := hidx ⟨x, hx⟩
    rw [← hx']; exact ha_mem_F (Nat.lt_succ_of_le hle)
  obtain ⟨hUo, hUmem, hUne, hUdisj⟩ :=
    (seq m).2.2.2.2.2 s (Finset.mem_powersetCard.mpr ⟨hsFm, hsc⟩)
  refine ⟨(seq m).1.2.2 s, hUo, Set.Subset.antisymm ?_ fun _ h ↦ h ▸ ⟨hUmem, s, ⟨hsA, hsc⟩, rfl⟩⟩
  rintro y ⟨hyU, t, ⟨htA, htc⟩, rfl⟩
  rw [Set.mem_singleton_iff]; by_contra hne
  by_cases htFm : t ⊆ (seq m).1.1
  · exact hUne t (Finset.mem_powersetCard.mpr ⟨htFm, htc⟩) (fun h ↦ hne (congrArg f h)) hyU
  · let r := t ∩ (seq m).1.1; let u := t \ (seq m).1.1
    have hrc : r.card < n := by
      rw [← htc]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq ↦ htFm (heq ▸ Finset.inter_subset_right)⟩)
    have huc : u.card = n - r.card := by
      have := Finset.card_inter_add_card_sdiff t (seq m).1.1
      change r.card + u.card = t.card at this; omega
    have huT : (u : Set ℕ) ⊆ (seq m).1.2.1 := fun z hz ↦ by
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hz) with ⟨hzt, hzFm⟩
      obtain ⟨j, rfl⟩ := htA (Finset.mem_coe.mpr hzt)
      have hmj : m ≤ j := by by_contra! hjm; exact hzFm (ha_mem_F hjm)
      exact hT_mono hmj (ha_mem_T j)
    have hru : t = r ∪ u := Finset.ext fun x ↦ by
      simp only [r, u, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    exact Set.disjoint_left.mp (hUdisj r (Finset.mem_powerset.mpr Finset.inter_subset_right) hrc)
      hyU ⟨t, ⟨u, huc, huT, fun x hx y hy ↦ (seq m).2.2.2.2.1 x (Finset.mem_inter.mp hx).2 y
        (huT (Finset.mem_coe.mpr hy)), hru⟩, rfl⟩

end Helpers

end TopologicalSpace

public section

namespace TopologicalSpace

/-! ### 4. Main Carlson–Hindman–Strauss Theorems -/

section MainTheorems

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (`Finset` form): for any Hausdorff space
`X`, arity `n : ℕ`, infinite set `N : Set ℕ`, and `f : Finset ℕ → X`, there exists an infinite
`A ⊆ N` such that `f '' {s : Finset ℕ | (s : Set ℕ) ⊆ A ∧ s.card = n}` is discrete. -/
theorem exists_infinite_isDiscrete_image_finset {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) {N : Set ℕ} (hN : N.Infinite) (f : Finset ℕ → X) :
    ∃ A ⊆ N, A.Infinite ∧ IsDiscrete (f '' {s : Finset ℕ | (s : Set ℕ) ⊆ A ∧ s.card = n}) := by
  induction n using Nat.strong_induction_on generalizing N f with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨N, Subset.rfl, hN, Set.Subsingleton.isDiscrete ?_⟩
      rintro _ ⟨s, ⟨_, hsc⟩, rfl⟩ _ ⟨t, ⟨_, htc⟩, rfl⟩
      rw [Finset.card_eq_zero.mp hsc, Finset.card_eq_zero.mp htc]
    · obtain ⟨M, hMN, hM_inf, I, hcan⟩ := Finset.exists_infinite_isCanonicalOn (k := n) hN f
      by_cases hI : I = Finset.univ
      · subst hI
        obtain ⟨A, hAM, hAinf, hdisc⟩ := exists_infinite_isDiscrete_of_injective
          hn f hM_inf ((Finset.isCanonicalOn_univ_iff).mp hcan)
        exact ⟨A, hAM.trans hMN, hAinf, hdisc⟩
      · have hk_lt : I.card < n := (Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hI⟩)).trans_eq (by simp)
        obtain ⟨M', g, hM'M, hM'inf, hfac⟩ := exists_canonical_factor hn hM_inf I f hcan
        obtain ⟨A, hAM', hAinf, hdisc⟩ := ih I.card hk_lt hM'inf g
        exact ⟨A, hAM'.trans (hM'M.trans hMN), hAinf, hdisc.mono (hfac A hAM')⟩

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (`DiscreteTopology` subtype form). -/
theorem exists_infinite_discreteTopology_image_finset {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) {N : Set ℕ} (hN : N.Infinite) (f : Finset ℕ → X) :
    ∃ A ⊆ N, A.Infinite ∧
      DiscreteTopology ↥(f '' {s : Finset ℕ | (s : Set ℕ) ⊆ A ∧ s.card = n}) := by
  obtain ⟨A, hAN, hAinf, hdisc⟩ := exists_infinite_isDiscrete_image_finset n hN f
  exact ⟨A, hAN, hAinf, isDiscrete_iff_discreteTopology.mp hdisc⟩

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (restricted subtype form): for
`f : {s : Finset ℕ // (s : Set ℕ) ⊆ N ∧ s.card = n} → X`, there exists an infinite `A ⊆ N` whose
`n`-element subsets map onto a discrete subset of `X`. -/
theorem exists_infinite_isDiscrete_image_subtype {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) {N : Set ℕ} (hN : N.Infinite)
    (f : {s : Finset ℕ // (s : Set ℕ) ⊆ N ∧ s.card = n} → X) :
    ∃ A ⊆ N, A.Infinite ∧ IsDiscrete
      (f '' {s : {s : Finset ℕ // (s : Set ℕ) ⊆ N ∧ s.card = n} | (s.1 : Set ℕ) ⊆ A}) := by
  classical
  have hs₀ : (Finset.range n).image (Nat.nth (· ∈ N)) ∈
      {s : Finset ℕ | (s : Set ℕ) ⊆ N ∧ s.card = n} := by
    refine ⟨fun x hx ↦ ?_, (Finset.card_image_of_injective _
      (Nat.nth_strictMono hN).injective).trans (Finset.card_range n)⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
    exact Nat.nth_mem_of_infinite hN i
  let f' : Finset ℕ → X := fun s ↦
    if h : (s : Set ℕ) ⊆ N ∧ s.card = n then f ⟨s, h⟩ else f ⟨_, hs₀⟩
  obtain ⟨A, hAN, hAinf, hdisc⟩ := exists_infinite_isDiscrete_image_finset n hN f'
  refine ⟨A, hAN, hAinf, hdisc.mono ?_⟩
  rintro _ ⟨⟨s, hsN, hsc⟩, hsA, rfl⟩; exact ⟨s, ⟨hsA, hsc⟩, by simp [f', hsN, hsc]⟩

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (restricted `DiscreteTopology` subtype
form). -/
theorem exists_infinite_discreteTopology_image_subtype {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) {N : Set ℕ} (hN : N.Infinite)
    (f : {s : Finset ℕ // (s : Set ℕ) ⊆ N ∧ s.card = n} → X) :
    ∃ A ⊆ N, A.Infinite ∧ DiscreteTopology
      ↥(f '' {s : {s : Finset ℕ // (s : Set ℕ) ⊆ N ∧ s.card = n} | (s.1 : Set ℕ) ⊆ A}) := by
  obtain ⟨A, hAN, hAinf, hdisc⟩ := exists_infinite_isDiscrete_image_subtype n hN f
  exact ⟨A, hAN, hAinf, isDiscrete_iff_discreteTopology.mp hdisc⟩

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (`n`-subset subtype form): for
`f : {s : Finset ℕ // s.card = n} → X`, there exists an infinite `A ⊆ N` with discrete image. -/
theorem exists_infinite_isDiscrete_image_subtype_card {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) {N : Set ℕ} (hN : N.Infinite) (f : {s : Finset ℕ // s.card = n} → X) :
    ∃ A ⊆ N, A.Infinite ∧
      IsDiscrete (f '' {s : {s : Finset ℕ // s.card = n} | (s.1 : Set ℕ) ⊆ A}) := by
  obtain ⟨A, hAN, hAinf, hdisc⟩ :=
    exists_infinite_isDiscrete_image_subtype n hN (fun s ↦ f ⟨s.1, s.2.2⟩)
  refine ⟨A, hAN, hAinf, hdisc.mono ?_⟩
  rintro _ ⟨⟨s, hsc⟩, hsA, rfl⟩; exact ⟨⟨s, hsA.trans hAN, hsc⟩, hsA, rfl⟩

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (countable infinite type form): for any
countable infinite type `α`, Hausdorff `X`, `n : ℕ`, and `f : {s : Finset α // s.card = n} → X`,
there exists an infinite `S : Set α` with discrete image. -/
theorem exists_infinite_isDiscrete_image_of_countable {α X : Type*} [Countable α] [Infinite α]
    [TopologicalSpace X] [T2Space X] (n : ℕ) (f : {s : Finset α // s.card = n} → X) :
    ∃ S : Set α, S.Infinite ∧
      IsDiscrete (f '' {s : {s : Finset α // s.card = n} | (s.1 : Set α) ⊆ S}) := by
  let e : ℕ ≃ α := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ α)).some
  obtain ⟨A, -, hAinf, hdisc⟩ := exists_infinite_isDiscrete_image_subtype_card n Set.infinite_univ
    (fun s ↦ f ⟨s.1.map e.toEmbedding, by rw [Finset.card_map, s.2]⟩)
  refine ⟨e '' A, hAinf.image e.injective.injOn, hdisc.mono ?_⟩
  rintro _ ⟨⟨s, hsc⟩, hsS, rfl⟩
  let t : Finset ℕ := s.map e.symm.toEmbedding
  have htA : (t : Set ℕ) ⊆ A := fun m hm ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hm) with ⟨a, ha, rfl⟩
    obtain ⟨k, hkA, hka⟩ := hsS (Finset.mem_coe.mpr ha); exact (e.symm_apply_eq.mpr hka.symm) ▸ hkA
  refine ⟨⟨t, (Finset.card_map _).trans hsc⟩, htA, congrArg f (Subtype.ext ?_)⟩
  ext a; simp [t]

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (`DiscreteTopology` countable infinite type
form). -/
theorem exists_infinite_discreteTopology_image_of_countable {α X : Type*} [Countable α]
    [Infinite α] [TopologicalSpace X] [T2Space X] (n : ℕ)
    (f : {s : Finset α // s.card = n} → X) :
    ∃ S : Set α, S.Infinite ∧
      DiscreteTopology ↥(f '' {s : {s : Finset α // s.card = n} | (s.1 : Set α) ⊆ S}) := by
  obtain ⟨S, hSinf, hdisc⟩ := exists_infinite_isDiscrete_image_of_countable n f
  exact ⟨S, hSinf, isDiscrete_iff_discreteTopology.mp hdisc⟩

/-- **Carlson–Hindman–Strauss Discrete Image Theorem** (countable infinite subset form on any
type `α`). -/
theorem exists_infinite_isDiscrete_image_set_of_countable {α X : Type*} [TopologicalSpace X]
    [T2Space X] (n : ℕ) {N : Set α} (hNc : N.Countable) (hNi : N.Infinite)
    (f : Finset α → X) :
    ∃ S ⊆ N, S.Infinite ∧
      IsDiscrete (f '' {s : Finset α | (s : Set α) ⊆ S ∧ s.card = n}) := by
  have hcnt : Countable N := hNc.to_subtype; have hinf : Infinite N := hNi.to_subtype
  obtain ⟨S₀, hS₀inf, hdisc⟩ := exists_infinite_isDiscrete_image_of_countable n
    (fun s : {s : Finset N // s.card = n} ↦ f (s.1.map (Function.Embedding.subtype _)))
  refine ⟨Subtype.val '' S₀, Subtype.coe_image_subset N S₀,
    hS₀inf.image Subtype.val_injective.injOn, hdisc.mono ?_⟩
  classical
  rintro _ ⟨s, ⟨hsS, hsc⟩, rfl⟩
  choose pre hpreS hpre_val using fun x : s ↦ hsS x.2
  have hinj : Function.Injective pre := fun x y hxy ↦
    Subtype.ext ((hpre_val x).symm.trans (congrArg Subtype.val hxy |>.trans (hpre_val y)))
  let t : Finset N := s.attach.map ⟨pre, hinj⟩
  refine ⟨⟨t, (Finset.card_map _).trans (Finset.card_attach.trans hsc)⟩, fun y hy ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨x, -, rfl⟩; exact hpreS x, congrArg f ?_⟩
  ext x; simp only [t, Finset.mem_map, Function.Embedding.coe_subtype, Function.Embedding.coeFn_mk,
    Finset.mem_attach, true_and]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hx⟩ ↦ (hx ▸ hpre_val a) ▸ a.2,
    fun hx ↦ ⟨pre ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hpre_val ⟨x, hx⟩⟩⟩

end MainTheorems

/-! ### 5. Sharpness and Concrete Real Witnesses -/

section Witnesses

/-- Every discrete subset of `CofiniteTopology ℕ` is finite. -/
theorem finite_of_isDiscrete_cofiniteNat {S : Set (CofiniteTopology ℕ)} (hS : IsDiscrete S) :
    S.Finite := by
  classical
  by_contra hSinf
  obtain ⟨y, hyS⟩ := Set.Infinite.nonempty hSinf
  obtain ⟨U, hUo, hUS⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hS y hyS
  have hUc := CofiniteTopology.isOpen_iff.mp hUo ⟨y, (hUS.symm.subset (Set.mem_singleton y)).1⟩
  exact hSinf ((hUc.union (Set.finite_singleton y)).subset fun z hz ↦
    if hzU : z ∈ U then Or.inr (hUS.subset ⟨hzU, hz⟩) else Or.inl hzU)

/-- `CofiniteTopology ℕ` is $T_1$ yet fails to be Hausdorff (`T2Space`). -/
theorem not_t2Space_cofiniteNat : ¬ T2Space (CofiniteTopology ℕ) := by
  intro hT2
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hUV⟩ :=
    t2_separation (by intro h; exact Nat.zero_ne_one (CofiniteTopology.of.injective h))
  have hUc := CofiniteTopology.isOpen_iff.mp hUo ⟨_, h0U⟩
  have hVc := CofiniteTopology.isOpen_iff.mp hVo ⟨_, h1V⟩
  have huniv : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
    have heq : (Set.univ : Set (CofiniteTopology ℕ)) = Uᶜ ∪ Vᶜ := by
      rw [← compl_inter, hUV.inter_eq, compl_empty]
    exact heq ▸ hUc.union hVc
  exact Set.infinite_univ (huniv.preimage CofiniteTopology.of.injective.injOn)

/-- On `CofiniteTopology ℕ`, the canonical `[ℕ]^1 → CofiniteTopology ℕ` embedding admits no infinite
subset with a discrete image, witnessing sharpness of `T2Space` even at arity `n = 1`. -/
theorem not_isDiscrete_cofiniteNat_singleton {A : Set ℕ} (hA : A.Infinite) :
    ¬ IsDiscrete ((fun s : {s : Finset ℕ // s.card = 1} ↦
      CofiniteTopology.of (s.1.min' (Finset.card_pos.mp (by omega)))) ''
        {s : {s : Finset ℕ // s.card = 1} | (s.1 : Set ℕ) ⊆ A}) := by
  intro hdisc
  have himg : CofiniteTopology.of '' A ⊆ (fun s : {s : Finset ℕ // s.card = 1} ↦
      CofiniteTopology.of (s.1.min' (Finset.card_pos.mp (by omega)))) ''
        {s : {s : Finset ℕ // s.card = 1} | (s.1 : Set ℕ) ⊆ A} := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨{a}, Finset.card_singleton a⟩, by simpa using ha, by simp⟩
  exact (hA.image CofiniteTopology.of.injective.injOn)
    (finite_of_isDiscrete_cofiniteNat (hdisc.mono himg))

/-- `CofiniteTopology ℕ` witnesses that `T2Space` cannot be weakened to `T1Space` in
`TopologicalSpace.exists_infinite_isDiscrete_image_subtype_card`, even for `n = 1`. -/
theorem exists_t1Space_not_t2Space_no_infinite_isDiscrete :
    ∃ (X : Type) (_ : TopologicalSpace X), T1Space X ∧ ¬ T2Space X ∧
      ∃ f : {s : Finset ℕ // s.card = 1} → X,
        ∀ A : Set ℕ, A.Infinite →
          ¬ IsDiscrete (f '' {s : {s : Finset ℕ // s.card = 1} | (s.1 : Set ℕ) ⊆ A}) :=
  ⟨CofiniteTopology ℕ, inferInstance, inferInstance, not_t2Space_cofiniteNat,
    fun s ↦ CofiniteTopology.of (s.1.min' (Finset.card_pos.mp (by omega))),
    fun _ hA ↦ not_isDiscrete_cofiniteNat_singleton hA⟩

/-- On all of `ℕ`, the reciprocal pair-sum map `s ↦ ∑ x ∈ s, (1 : ℝ) / (x + 1)` does not have a
discrete image on `[ℕ]^2` because `1/2 = 1/(2+1) + 1/(5+1)` is the limit of `1/(1+1) + 1/(b+1)`. -/
theorem not_isDiscrete_inv_succ_pair_univ :
    ¬ IsDiscrete ((fun s : Finset ℕ ↦ ∑ x ∈ s, (1 : ℝ) / ((x : ℝ) + 1)) ''
      {s : Finset ℕ | s.card = 2}) := by
  intro hdisc
  have hmem : (1 / 2 : ℝ) ∈ (fun s : Finset ℕ ↦ ∑ x ∈ s, (1 : ℝ) / ((x : ℝ) + 1)) ''
      {s : Finset ℕ | s.card = 2} :=
    ⟨{2, 5}, by decide, by dsimp only; rw [Finset.sum_pair (by decide)]; norm_num⟩
  obtain ⟨U, hUo, hUeq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc _ hmem
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUo (1 / 2 : ℝ)
    (hUeq.symm.subset (Set.mem_singleton _)).1
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hεpos
  let b := N + 3
  have hmem_b : (1 / 2 + 1 / ((b : ℝ) + 1) : ℝ) ∈ (fun s : Finset ℕ ↦
      ∑ x ∈ s, (1 : ℝ) / ((x : ℝ) + 1)) '' {s : Finset ℕ | s.card = 2} :=
    ⟨{1, b}, Finset.card_pair (by omega), by dsimp only; rw [Finset.sum_pair (by omega)]; norm_num⟩
  have hdist : (1 / 2 + 1 / ((b : ℝ) + 1) : ℝ) ∈ Metric.ball (1 / 2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq,
      show (1 / 2 + 1 / ((b : ℝ) + 1) - 1 / 2 : ℝ) = 1 / ((b : ℝ) + 1) by ring,
      abs_of_pos (one_div_pos.mpr (by positivity))]
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : N + 1 ≤ b + 1))) hN
  have heq := hUeq.subset ⟨hball hdist, hmem_b⟩; rw [Set.mem_singleton_iff] at heq
  exact (one_div_ne_zero (by positivity)) (by linarith : (1 / ((b : ℝ) + 1) : ℝ) = 0)

private lemma inv_succ_pow_two_sub_one_gap {j k j' k' : ℕ} (hjk : j < k) (hjk' : j' < k')
    (hne : j ≠ j' ∨ k ≠ k') :
    (1 / 2 : ℝ) ^ (k + 2) ≤ |((1 / 2 : ℝ) ^ (j' + 1) + (1 / 2 : ℝ) ^ (k' + 1)) -
      ((1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (k + 1))| := by
  have hp_pos : ∀ m : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ m := fun m ↦ by positivity
  have hp_anti : ∀ {a b : ℕ}, a ≤ b → (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a := fun hab ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hp_succ : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [pow_succ']; ring
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · have hy := add_le_add (hp_anti (by omega : j + 2 ≤ j' + 1))
      (hp_anti (by omega : j + 3 ≤ k' + 1))
    have hx : (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
      linarith [hp_pos (k + 1)]
    have := hp_succ (j + 1); have := hp_succ (j + 2); have := hp_anti (by omega : j + 3 ≤ k + 2)
    rw [← neg_sub]; exact (by linarith : (1 / 2 : ℝ) ^ (k + 2) ≤ _).trans (neg_le_abs _)
  · have hkne : k ≠ k' := hne.resolve_left (fun h ↦ h rfl)
    rw [show ((1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (k' + 1)) -
        ((1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) ^ (k' + 1) - (1 / 2 : ℝ) ^ (k + 1) by ring]
    rcases lt_or_gt_of_ne hkne with hklt' | hk'lt
    · have := hp_anti (by omega : k + 2 ≤ k' + 1); have := hp_succ (k + 1)
      rw [← neg_sub]; exact (by linarith : (1 / 2 : ℝ) ^ (k + 2) ≤ _).trans (neg_le_abs _)
    · have := hp_anti (by omega : k' + 1 ≤ k); have := hp_succ k; have := hp_succ (k + 1)
      exact (by linarith [hp_pos (k + 2)] : (1 / 2 : ℝ) ^ (k + 2) ≤ _).trans (le_abs_self _)
  · have hy : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ (j' + 1) + (1 / 2 : ℝ) ^ (k' + 1) := by
      have := hp_anti (by omega : j' + 1 ≤ j); linarith [hp_pos (k' + 1)]
    have hx := add_le_add (le_refl ((1 / 2 : ℝ) ^ (j + 1))) (hp_anti (by omega : j + 2 ≤ k + 1))
    have := hp_succ j; have := hp_succ (j + 1); have := hp_anti (by omega : j + 2 ≤ k + 2)
    exact (by linarith : (1 / 2 : ℝ) ^ (k + 2) ≤ _).trans (le_abs_self _)

/-- Restricting the reciprocal pair-sum map `s ↦ ∑ x ∈ s, (1 : ℝ) / (x + 1)` to `[A]^2` for the
infinite set `A = {2^(k+1) - 1 | k ∈ ℕ}` yields a discrete subset of `ℝ`. -/
theorem isDiscrete_inv_succ_pair_pow_two_sub_one :
    IsDiscrete ((fun s : Finset ℕ ↦ ∑ x ∈ s, (1 : ℝ) / ((x : ℝ) + 1)) ''
      {s : Finset ℕ | (s : Set ℕ) ⊆ Set.range (fun k : ℕ ↦ 2 ^ (k + 1) - 1) ∧ s.card = 2}) := by
  classical
  let g : ℕ → ℕ := fun k ↦ 2 ^ (k + 1) - 1
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun k ↦ by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    dsimp only [g]; omega
  have hg_val : ∀ k : ℕ, (1 : ℝ) / ((g k : ℝ) + 1) = (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hr : (g k : ℝ) + 1 = (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow (k + 1) 2 (by decide))
    rw [hr, one_div, ← inv_pow, ← one_div]
  have hpair : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Set.range g → s.card = 2 →
      ∃ j k : ℕ, j < k ∧ s = {g j, g k} ∧
        (∑ x ∈ s, (1 : ℝ) / ((x : ℝ) + 1)) = (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
    intro s hsA hsc
    obtain ⟨j, hj⟩ := hsA (Finset.orderEmbOfFin_mem s hsc 0)
    obtain ⟨k, hk⟩ := hsA (Finset.orderEmbOfFin_mem s hsc 1)
    have hjk : j < k := hg_mono.lt_iff_lt.mp
      (by rw [hj, hk]; exact (s.orderEmbOfFin hsc).strictMono (by decide))
    have hseq : s = {g j, g k} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rcases Set.mem_range.mp ((Finset.range_orderEmbOfFin s hsc).ge (Finset.mem_coe.mpr hx))
        with ⟨⟨_ | _ | _, _⟩, rfl⟩ <;> [rw [hj]; rw [hk]; omega] <;> simp)
      (by rw [Finset.card_pair (hg_mono hjk).ne, hsc])
    exact ⟨j, k, hjk, hseq, by rw [hseq, Finset.sum_pair (hg_mono hjk).ne, hg_val j, hg_val k]⟩
  rw [isDiscrete_iff_forall_mem_exists_isOpen]; rintro _ ⟨s, ⟨hsA, hsc⟩, rfl⟩
  obtain ⟨j, k, hjk, -, hxs⟩ := hpair s hsA hsc
  refine ⟨Metric.ball (∑ x ∈ s, (1 : ℝ) / ((x : ℝ) + 1)) ((1 / 2 : ℝ) ^ (k + 2)),
    Metric.isOpen_ball, Set.Subset.antisymm ?_ fun _ h ↦ h ▸ ⟨Metric.mem_ball_self
      (by positivity), s, ⟨hsA, hsc⟩, rfl⟩⟩
  rintro _ ⟨hball, t, ⟨htA, htc⟩, rfl⟩; rw [Set.mem_singleton_iff]
  obtain ⟨j', k', hjk', -, hyt⟩ := hpair t htA htc; dsimp only; rw [hxs, hyt]; by_contra hne
  have hjk_ne : j ≠ j' ∨ k ≠ k' := by
    by_contra hcon; push Not at hcon; exact hne (by rw [hcon.1, hcon.2])
  have hgap := inv_succ_pow_two_sub_one_gap hjk hjk' hjk_ne
  dsimp only at hball; rw [Metric.mem_ball, Real.dist_eq, hyt, hxs] at hball; linarith

/-- Unlike `s ↦ ∑ x ∈ s, 1/(x+1)`, the maximum-element reciprocal map
`s ↦ 1/(max s + 1)` already has a discrete image on all of `[ℕ]^2`. -/
theorem isDiscrete_inv_succ_max_pair_univ :
    IsDiscrete ((fun s : Finset ℕ ↦
      if h : s.Nonempty then (1 : ℝ) / ((s.max' h : ℝ) + 1) else 0) ''
      {s : Finset ℕ | s.card = 2}) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]; rintro _ ⟨s, hsc, rfl⟩
  have hsne : s.Nonempty := Finset.card_pos.mp (hsc ▸ by decide); let b := s.max' hsne
  have hb_pos : 1 ≤ b := by have := Finset.min'_lt_max'_of_card s (hsc ▸ by decide); omega
  let ε : ℝ := 1 / (((b : ℝ) + 1) * ((b : ℝ) + 2))
  refine ⟨Metric.ball (if h : s.Nonempty then (1 : ℝ) / ((s.max' h : ℝ) + 1) else 0) ε,
    Metric.isOpen_ball, Set.Subset.antisymm ?_ fun _ h ↦
      h ▸ ⟨Metric.mem_ball_self (by dsimp only [ε]; positivity), s, hsc, rfl⟩⟩
  rintro _ ⟨hball, t, htc, rfl⟩; have htne : t.Nonempty := Finset.card_pos.mp (htc ▸ by decide)
  let b' := t.max' htne
  simp only [hsne, htne, ↓reduceDIte, Metric.mem_ball, Real.dist_eq, Set.mem_singleton_iff]
    at hball ⊢
  change |1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1)| < ε at hball
  change (1 : ℝ) / ((b' : ℝ) + 1) = (1 : ℝ) / ((b : ℝ) + 1); by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (by rw [h]) : b' ≠ b) with hlt | hgt
  · have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (b' : ℝ) + 1)
      (by exact_mod_cast hlt : (b' : ℝ) + 1 ≤ b)
    have : (1 : ℝ) / (b : ℝ) - 1 / ((b : ℝ) + 1) = 1 / ((b : ℝ) * ((b : ℝ) + 1)) := by
      field_simp; ring
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb_pos
    have : ε ≤ 1 / ((b : ℝ) * ((b : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith [le_abs_self (1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1))]
  · have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (b : ℝ) + 2)
      (by exact_mod_cast (by omega : b + 2 ≤ b' + 1) : (b : ℝ) + 2 ≤ (b' : ℝ) + 1)
    have : (1 : ℝ) / ((b : ℝ) + 1) - 1 / ((b : ℝ) + 2) = ε := by dsimp only [ε]; field_simp; ring
    linarith [neg_le_abs (1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1))]

end Witnesses

end TopologicalSpace

end
