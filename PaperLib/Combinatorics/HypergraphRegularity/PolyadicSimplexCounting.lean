module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicCounting
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicCountingTools
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Part-Size `r = 1` Simplex Counting and Box-Sum Regularity Equivalence

Under standard Lean axioms, polyadic counting and quasirandomness infrastructure built on
`TauCeti.rawBoxSum`,
`TauCeti.abs_sum_mul_prod_pow_le_rawBoxSum`, and `TauCeti.rawBoxSum_le_of_isPolyadRegular`:

* Centered `j`-partite tensors (`centeredPartiteTensor`) and forward box-sum bounds from
  `(δ, d, 1)`-polyadic and partite-polyadic regularity (`rawBoxSum_centeredPartiteTensor_le`,
  `rawBoxSum_centeredPartiteTensor_le_of_isPartitePolyadicRegular`).
* Quantitative converses from `rawBoxSum` to `(ε, d, 1)`-regularity
  (`abs_card_inter_partiteCliques_sub_mul_pow_le_rawBoxSum`, `isPolyadicRegular_of_rawBoxSum`,
  `isPartitePolyadicRegular_of_rawBoxSum`).
* Arbitrary-part-size `r = 1` Kohayakawa–Rödl–Skokan simplex counting
  (`HypergraphComplex.simplexCliques`, `abs_card_simplexCliques_sub_expected_le`) and
  multiplicative corollaries (`exists_eps_simplex_counting`, `_uniform`, `_top_varying`).
-/

public section

open Finset

namespace TauCeti

/-! ### Box-sum invariance and centered partite tensors -/

section PartiteTensorBoxNorm

/-- If any coordinate domain `α i` is empty (`j = m + 1 ≥ 1`), then `rawBoxSum f = 0`. -/
theorem rawBoxSum_eq_zero_of_isEmpty :
    ∀ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
      (f : (∀ i : Fin (m + 1), α i) → ℝ), (∃ i, IsEmpty (α i)) → rawBoxSum f = 0
  | 0, α, _, _, ⟨i, hi⟩ => by
    rw [rawBoxSum_succ]
    have h0 : IsEmpty (α 0) := by rwa [show i = 0 from Fin.ext (by omega)] at hi
    exact sum_eq_zero fun u _ ↦ (h0.false u).elim
  | _ + 1, _, _, _, ⟨i, hi⟩ => by
    rw [rawBoxSum_succ]
    exact Fin.cases (fun h0 ↦ sum_eq_zero fun u _ ↦ (h0.false u).elim)
      (fun k hk ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦
        rawBoxSum_eq_zero_of_isEmpty _ ⟨k, hk⟩) i hi

/-- `rawBoxSum` is invariant under coordinatewise equivalences `φ : ∀ i, α i ≃ β i`. -/
theorem rawBoxSum_comp_equiv.{u} :
    ∀ {j : ℕ} {α β : Fin j → Type u} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
      (φ : ∀ i : Fin j, α i ≃ β i) (g : (∀ i : Fin j, β i) → ℝ),
      rawBoxSum (fun x ↦ g (fun i ↦ φ i (x i))) = rawBoxSum g
  | 0, α, β, instα, instβ, _, _ => by
    obtain rfl : α = β := funext fun i ↦ i.elim0
    obtain rfl : instα = instβ := funext fun i ↦ i.elim0
    congr 1; funext x; congr 1; funext i; exact i.elim0
  | m + 1, _, β, _, _, φ, g => by
    rw [rawBoxSum_succ, rawBoxSum_succ, ← Equiv.sum_comp (φ 0)]
    refine sum_congr rfl fun u₀ _ ↦ by
      rw [← Equiv.sum_comp (φ 0)]
      exact sum_congr rfl fun u₁ _ ↦ (congrArg rawBoxSum (funext fun y ↦ by
        congr 1 <;> exact congrArg g (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i))).trans <|
        rawBoxSum_comp_equiv (fun i : Fin m ↦ φ i.succ)
          (fun y : ∀ i : Fin m, β i.succ ↦ g (Fin.cons (φ 0 u₀) y) * g (Fin.cons (φ 0 u₁) y))

variable {V : Type*} [DecidableEq V]

/-- Canonical centered `j`-partite indicator tensor of `H` relative to `G` at density `d` across
vertex parts `P : Fin j → Finset V`. -/
def centeredPartiteTensor {j : ℕ} (P : Fin j → Finset V) (H G : Finset (Finset V)) (d : ℝ)
    (x : ∀ i : Fin j, {v : V // v ∈ P i}) : ℝ :=
  if (univ.image fun i ↦ (x i).1) ∈ supportedCliques (univ.biUnion P) (j - 1) j G then
    (if (univ.image fun i ↦ (x i).1) ∈ H then 1 else 0) - d else 0

/-- Definitional equality unfolding `centeredPartiteTensor P H G d`. -/
lemma centeredPartiteTensor_def {j : ℕ} (P : Fin j → Finset V) (H G : Finset (Finset V)) (d : ℝ) :
    centeredPartiteTensor P H G d = fun x ↦
      if (univ.image fun i ↦ (x i).1) ∈ supportedCliques (univ.biUnion P) (j - 1) j G then
        (if (univ.image fun i ↦ (x i).1) ∈ H then 1 else 0) - d else 0 := by rfl

/-- Pointwise evaluation of `centeredPartiteTensor P H G d`. -/
@[simp, grind =] lemma centeredPartiteTensor_apply {j : ℕ} (P : Fin j → Finset V)
    (H G : Finset (Finset V)) (d : ℝ) (x : ∀ i : Fin j, {v : V // v ∈ P i}) :
    centeredPartiteTensor P H G d x =
      if (univ.image fun i ↦ (x i).1) ∈ supportedCliques (univ.biUnion P) (j - 1) j G then
        (if (univ.image fun i ↦ (x i).1) ∈ H then 1 else 0) - d else 0 := by rfl

omit [DecidableEq V] in
private lemma tupleVal_injective {j : ℕ} {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) (x : ∀ i : Fin j, {v : V // v ∈ P i}) :
    Function.Injective (fun i : Fin j ↦ (x i).1) := fun i r hir ↦ by
  dsimp only at hir; by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) (x i).2 (hir ▸ (x r).2)

private lemma filter_image_eq {α : Type*} {f : α → V} {S : Finset α} {g : Finset V}
    (hg : g ⊆ S.image f) : (S.filter fun a ↦ f a ∈ g).image f = g := by
  ext v; simp only [mem_image, mem_filter]
  exact ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv,
    fun hv ↦ let ⟨a, ha, hEq⟩ := mem_image.mp (hg hv); ⟨a, ⟨ha, hEq.symm ▸ hv⟩, hEq⟩⟩

private lemma tupleImage_injective {j : ℕ} {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    Function.Injective (fun x : ∀ i : Fin j, {v : V // v ∈ P i} ↦
      univ.image fun i ↦ (x i).1) := fun x y hxy ↦ funext fun i ↦ by
  dsimp only at hxy
  rcases mem_image.mp (hxy ▸ mem_image_of_mem (fun r ↦ (x r).1) (mem_univ i)) with ⟨r, _, hrx⟩
  obtain rfl : r = i := by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (y r).2 (hrx.symm ▸ (x i).2)
  exact Subtype.ext hrx.symm

private lemma tupleImage_transversal {j : ℕ} {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) (x : ∀ i : Fin j, {v : V // v ∈ P i})
    (S : Finset (Fin j)) :
    (S.image fun i ↦ (x i).1) ∈ (S.biUnion P).powersetCard #S ∧
      ∀ i ∈ S, #((S.image fun r ↦ (x r).1) ∩ P i) = 1 :=
  ⟨mem_powersetCard.mpr ⟨fun _ hv ↦
      let ⟨i, hi, hEq⟩ := mem_image.mp hv; hEq ▸ mem_biUnion.mpr ⟨i, hi, (x i).2⟩,
      card_image_of_injective S (tupleVal_injective hdisj x)⟩,
    fun i hi ↦ by
      rw [show (S.image fun r ↦ (x r).1) ∩ P i = {(x i).1} by
        ext v; simp only [mem_inter, mem_image, mem_singleton]
        refine ⟨fun ⟨⟨r, _, hrv⟩, hvP⟩ ↦ ?_, fun h ↦ ⟨⟨i, hi, h.symm⟩, h ▸ (x i).2⟩⟩
        obtain rfl : r = i := by
          by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (x r).2 (hrv ▸ hvP)
        exact hrv.symm, card_singleton]⟩

private lemma tupleImage_surj {j : ℕ} {P : Fin j → Finset V} {M : Finset V}
    (hMp : M ∈ (univ.biUnion P).powersetCard j) (hcross : ∀ i : Fin j, #(M ∩ P i) = 1) :
    ∃ x : ∀ i : Fin j, {v : V // v ∈ P i}, (univ.image fun i ↦ (x i).1) = M := by
  classical
  have hex := fun i ↦ card_eq_one.mp (hcross i)
  refine ⟨fun i ↦ ⟨(hex i).choose, (mem_inter.mp ((hex i).choose_spec ▸ mem_singleton_self _)).2⟩,
    by ext v; simp only [mem_image, mem_univ, true_and]
       exact ⟨fun ⟨i, hiv⟩ ↦ hiv ▸ (mem_inter.mp ((hex i).choose_spec ▸ mem_singleton_self _)).1,
         fun hv ↦ let ⟨i, _, hvi⟩ := mem_biUnion.mp ((mem_powersetCard.mp hMp).1 hv)
           ⟨i, (mem_singleton.mp ((hex i).choose_spec ▸ mem_inter.mpr ⟨hv, hvi⟩)).symm⟩⟩⟩

private lemma tupleImage_mem_supported_iff {j : ℕ} {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) (G : Finset (Finset V))
    (x : ∀ i : Fin j, {v : V // v ∈ P i}) :
    (univ.image fun i ↦ (x i).1) ∈ supportedCliques (univ.biUnion P) (j - 1) j G ↔
      (univ.image fun i ↦ (x i).1) ∈ HypergraphComplex.partiteCliques P univ G := by
  have htr := tupleImage_transversal hdisj x univ
  simp only [card_univ, Fintype.card_fin, mem_univ, forall_true_left] at htr
  simp [mem_supportedCliques, HypergraphComplex.mem_partiteCliques, htr.1, htr.2]

private lemma card_inter_eq_one_of_le_one {j : ℕ} {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) {M : Finset V}
    (hMsub : M ⊆ univ.biUnion P) (hMcard : #M = j) (hle : ∀ i : Fin j, #(M ∩ P i) ≤ 1) :
    ∀ i : Fin j, #(M ∩ P i) = 1 := fun i ↦ by
  have hsum : ∑ r : Fin j, #(M ∩ P r) = j := by
    rw [← card_biUnion fun _ _ _ _ hne ↦ (hdisj hne).mono inter_subset_right inter_subset_right,
      show (univ.biUnion fun r : Fin j ↦ M ∩ P r) = M by
        ext v; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
        exact ⟨fun ⟨_, hv, _⟩ ↦ hv,
          fun hv ↦ let ⟨r, _, hvr⟩ := mem_biUnion.mp (hMsub hv); ⟨r, hv, hvr⟩⟩, hMcard]
  by_contra hne1
  have hlt := sum_lt_sum (s := univ) (fun r _ ↦ hle r) ⟨i, mem_univ i, by have := hle i; omega⟩
  rw [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt; omega

/-- For `3 ≤ j` and pairwise disjoint parts `P : Fin j → Finset V`, if every `(j - 1)`-edge in `G`
meets each `P i` in at most one vertex, then every clique in
`supportedCliques (univ.biUnion P) (j - 1) j G` is transversal across `P`. -/
lemma supportedCliques_subset_partiteCliques_of_crossing {j : ℕ} (hj : 3 ≤ j)
    {P : Fin j → Finset V} (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {G : Finset (Finset V)} (hG : ∀ e ∈ G, ∀ i : Fin j, #(e ∩ P i) ≤ 1) :
    supportedCliques (univ.biUnion P) (j - 1) j G ⊆ HypergraphComplex.partiteCliques P univ G := by
  intro M hM; rcases mem_supportedCliques.mp hM with ⟨hMp, hMG⟩
  rcases mem_powersetCard.mp hMp with ⟨hMsub, hMcard⟩
  have hle1 : ∀ i : Fin j, #(M ∩ P i) ≤ 1 := fun i ↦ by
    by_contra hgt; push Not at hgt; obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
    obtain ⟨w, hw⟩ : (M \ {u, v}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset fun x hx ↦
        (mem_insert.mp hx).elim (· ▸ (mem_inter.mp hu).1)
          (fun h ↦ mem_singleton.mp h ▸ (mem_inter.mp hv).1), card_pair huv, hMcard]; omega
    have hle := hG (M.erase w) (hMG (mem_powersetCard.mpr
      ⟨erase_subset _ _, by rw [card_erase_of_mem (mem_sdiff.mp hw).1, hMcard]⟩)) i
    have h2 : 2 ≤ #(M.erase w ∩ P i) := (card_pair huv).symm ▸ card_le_card fun x hx ↦
      have hx' : x ∈ M ∩ P i := (mem_insert.mp hx).elim (· ▸ hu) (fun h ↦ mem_singleton.mp h ▸ hv)
      mem_inter.mpr ⟨mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp hw).2 (h ▸ hx), (mem_inter.mp hx').1⟩,
        (mem_inter.mp hx').2⟩
    omega
  refine HypergraphComplex.mem_partiteCliques.mpr ?_
  simpa only [card_univ, Fintype.card_fin, mem_univ, forall_true_left] using
    ⟨hMp, card_inter_eq_one_of_le_one hdisj hMsub hMcard hle1, hMG⟩

private lemma supportedCliques_eq_partiteCliques_of_subset {j : ℕ} {P : Fin j → Finset V}
    {G Q : Finset (Finset V)} (hcross : supportedCliques (univ.biUnion P) (j - 1) j G ⊆
      HypergraphComplex.partiteCliques P univ G) (hQ : Q ⊆ G) :
    supportedCliques (univ.biUnion P) (j - 1) j Q = HypergraphComplex.partiteCliques P univ Q := by
  ext M; simp only [mem_supportedCliques, HypergraphComplex.mem_partiteCliques, card_univ,
    Fintype.card_fin, mem_univ, forall_true_left]
  exact ⟨fun ⟨hMp, hMQ⟩ ↦ ⟨hMp, fun i ↦ (HypergraphComplex.mem_partiteCliques.mp
    (hcross (mem_supportedCliques.mpr ⟨hMp, hMQ.trans hQ⟩))).2.1 i (mem_univ i), hMQ⟩,
    fun ⟨hMp, _, hMQ⟩ ↦ ⟨hMp, hMQ⟩⟩

private lemma partiteCliques_reindex {ℓ : ℕ} {P : Fin ℓ → Finset V}
    {S : Finset (Fin ℓ)} (eS : Fin #S ≃ S) (Q : Finset (Finset V)) :
    HypergraphComplex.partiteCliques (fun i ↦ P (eS i).1) univ Q =
      HypergraphComplex.partiteCliques P S Q := by
  have hbiU : (univ.biUnion fun i : Fin #S ↦ P (eS i).1) = S.biUnion P := by
    ext v; simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(eS i).1, (eS i).2, hi⟩,
      fun ⟨a, ha, hv⟩ ↦ ⟨eS.symm ⟨a, ha⟩, by simpa using hv⟩⟩
  ext M; simp only [HypergraphComplex.mem_partiteCliques, hbiU, card_univ, Fintype.card_fin,
    mem_univ, forall_true_left]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h a ha ↦ by simpa using h (eS.symm ⟨a, ha⟩), fun h i ↦ h (eS i).1 (eS i).2⟩

private lemma rawBoxSum_centeredPartiteTensor_le_of_partiteReg {j : ℕ} (hj : 1 ≤ j)
    {P : Fin j → Finset V} (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {H G : Finset (Finset V)}
    (hreg : ∀ Q ⊆ G, 0 < #(HypergraphComplex.partiteCliques P univ Q) →
      δ * (#(HypergraphComplex.partiteCliques P univ G) : ℝ) ≤
        (#(HypergraphComplex.partiteCliques P univ Q) : ℝ) →
      |(#(H ∩ HypergraphComplex.partiteCliques P univ Q) : ℝ) /
        (#(HypergraphComplex.partiteCliques P univ Q) : ℝ) - d| ≤ δ) :
    rawBoxSum (centeredPartiteTensor P H G d) ≤
      (2 : ℝ) ^ j * δ * (∏ i : Fin j, (#(P i) : ℝ)) ^ 2 := by
  by_cases hne : ∀ i : Fin j, (P i).Nonempty
  swap
  · push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [rawBoxSum_eq_zero_of_isEmpty _ ⟨i₀, ⟨fun v ↦ notMem_empty v.1 (hi₀ ▸ v.2)⟩⟩]; positivity
  classical
  set U : Finset V := univ.biUnion P; let W := {v : V // v ∈ U}
  let liftPart (i : Fin j) : Finset W := univ.filter fun w : W ↦ w.1 ∈ P i
  have hlift_disj : Pairwise fun i i' ↦ Disjoint (liftPart i) (liftPart i') := fun _ _ h ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp (hdisj h) (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hlift_ne : ∀ i, (liftPart i).Nonempty := fun i ↦ let ⟨v, hv⟩ := hne i
    ⟨⟨v, mem_biUnion.mpr ⟨i, mem_univ i, hv⟩⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hlift_inj : Function.Injective liftPart := fun i _ hEq ↦ by
    by_contra h; obtain ⟨w, hw⟩ := hlift_ne i
    exact Finset.disjoint_left.mp (hlift_disj h) hw (hEq ▸ hw)
  let P₁ : Finpartition (univ : Finset W) :=
    { parts := univ.image liftPart
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
        rcases mem_image.mp hA with ⟨_, _, rfl⟩; rcases mem_image.mp hB with ⟨_, _, rfl⟩
        exact hlift_disj fun h ↦ hAB (congrArg liftPart h)
      sup_parts := by
        ext w; simp only [mem_sup, mem_image, mem_univ, true_and, iff_true]
        obtain ⟨i, _, hwi⟩ := mem_biUnion.mp w.2
        exact ⟨liftPart i, ⟨i, rfl⟩, mem_filter.mpr ⟨mem_univ _, hwi⟩⟩
      bot_notMem := fun hbot ↦ by
        rcases mem_image.mp hbot with ⟨i, _, hi⟩; exact (hlift_ne i).ne_empty hi }
  let eI : Fin j ≃ P₁.parts := Equiv.ofBijective
    (fun i ↦ ⟨liftPart i, mem_image_of_mem liftPart (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hlift_inj (congrArg Subtype.val h),
      fun ⟨_, h⟩ ↦ let ⟨i, _, hi⟩ := mem_image.mp h; ⟨i, Subtype.ext hi⟩⟩
  let pull (e : Finset W) : Finset V := e.image Subtype.val
  let push (e : Finset V) : Finset W := univ.filter fun w : W ↦ w.1 ∈ e
  have hpull_inj : Function.Injective pull := Function.LeftInverse.injective (g := push) fun M ↦ by
    ext w; simp [push, pull]
  have hpull_push : ∀ {e : Finset V}, e ⊆ U → pull (push e) = e := fun he ↦ by
    ext v; simp only [pull, push, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hw, hEq⟩ ↦ hEq ▸ hw, fun hv ↦ ⟨⟨v, he hv⟩, hv, rfl⟩⟩
  let H_W : Finset (Finset W) := univ.filter fun M ↦ pull M ∈ H
  let G_W : Finset (Finset W) := univ.filter fun M ↦ pull M ∈ G
  have hcross_W : ∀ M : Finset W, M ∈ crossEdges P₁ j ↔
      #M = j ∧ ∀ i : Fin j, #(M ∩ liftPart i) = 1 := fun M ↦ by
    rw [mem_crossEdges, mem_powersetCard]; simp only [subset_univ, true_and]
    exact ⟨fun ⟨hMc, hle⟩ ↦ ⟨hMc, card_inter_eq_one_of_le_one hlift_disj
        (fun w _ ↦ let ⟨i, _, hi⟩ := mem_biUnion.mp w.2
          mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
        hMc fun i ↦ hle (liftPart i) (mem_image_of_mem _ (mem_univ i))⟩,
      fun ⟨hMc, h1⟩ ↦ ⟨hMc, fun _ hA ↦ let ⟨i, _, hi⟩ := mem_image.mp hA; hi ▸ (h1 i).le⟩⟩
  have hcliques_iff : ∀ (Q_W : Finset (Finset W)) (M : Finset W),
      M ∈ polyadSupportedCliques P₁ j Q_W ↔
        pull M ∈ HypergraphComplex.partiteCliques P univ (Q_W.image pull) := fun Q_W M ↦ by
    rw [mem_polyadSupportedCliques, mem_supportedCliques, hcross_W,
      HypergraphComplex.mem_partiteCliques, mem_powersetCard, mem_powersetCard]
    simp only [subset_univ, true_and, card_univ, Fintype.card_fin, mem_univ, forall_true_left]
    have hcardM : #(pull M) = #M := card_image_of_injective M Subtype.val_injective
    have hci : ∀ i : Fin j, #(pull M ∩ P i) = #(M ∩ liftPart i) := fun i ↦ by
      rw [show pull M ∩ P i = pull (M ∩ liftPart i) by
          ext v; simp only [pull, liftPart, mem_inter, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨⟨w, h1, h2⟩, h3⟩ ↦ ⟨w, ⟨h1, h2 ▸ h3⟩, h2⟩,
            fun ⟨w, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨w, h1, h3⟩, h3 ▸ h2⟩⟩,
        card_image_of_injective _ Subtype.val_injective]
    have hps : M.powersetCard (j - 1) ⊆ Q_W ↔ (pull M).powersetCard (j - 1) ⊆ Q_W.image pull :=
      ⟨fun hsub f hf ↦ by
        have hfg := filter_image_eq (mem_powersetCard.mp hf).1
        exact mem_image.mpr ⟨_, hsub (mem_powersetCard.mpr ⟨filter_subset _ _,
          by rw [← card_image_of_injective _ Subtype.val_injective, hfg,
            (mem_powersetCard.mp hf).2]⟩), hfg⟩,
      fun hsub g hg ↦ by
        rcases mem_image.mp (hsub (mem_powersetCard.mpr
          ⟨image_subset_image (mem_powersetCard.mp hg).1,
            by rw [card_image_of_injective _ Subtype.val_injective,
              (mem_powersetCard.mp hg).2]⟩)) with ⟨_, hg', hEq⟩
        exact hpull_inj hEq ▸ hg'⟩
    simp only [hcardM, hci, hps]
    exact ⟨fun ⟨⟨h1, h2⟩, _, h4⟩ ↦
        ⟨⟨fun _ hv ↦ let ⟨w, _, hw⟩ := mem_image.mp hv; hw ▸ w.2, h1⟩, h4, h2⟩,
      fun ⟨⟨_, h1⟩, h4, h2⟩ ↦ ⟨⟨h1, h2⟩, h1, h4⟩⟩
  have hcliques_img : ∀ Q_W : Finset (Finset W), (polyadSupportedCliques P₁ j Q_W).image pull =
      HypergraphComplex.partiteCliques P univ (Q_W.image pull) := fun Q_W ↦ by
    ext M_V; simp only [mem_image]
    exact ⟨fun ⟨M, hM, hEq⟩ ↦ hEq ▸ (hcliques_iff Q_W M).mp hM, fun hM_V ↦
      have hsub := (mem_powersetCard.mp (HypergraphComplex.mem_partiteCliques.mp hM_V).1).1
      ⟨push M_V, (hcliques_iff Q_W _).mpr ((hpull_push hsub).symm ▸ hM_V), hpull_push hsub⟩⟩
  have hK_G_eq : (polyadSupportedCliques P₁ j G_W).image pull =
      HypergraphComplex.partiteCliques P univ G := by
    rw [hcliques_img]; ext M; simp only [HypergraphComplex.mem_partiteCliques]
    exact and_congr_right fun hMp ↦ and_congr_right fun _ ↦
      ⟨fun h f hf ↦ let ⟨e, he, hEq⟩ := mem_image.mp (h hf); hEq ▸ (mem_filter.mp he).2,
        fun h f hf ↦ have hfU := (mem_powersetCard.mp hf).1.trans (mem_powersetCard.mp hMp).1
          mem_image.mpr ⟨push f, mem_filter.mpr ⟨mem_univ _, (hpull_push hfU).symm ▸ h hf⟩,
            hpull_push hfU⟩⟩
  have hreg_W : IsPolyadRegular P₁ j δ d 1 H_W G_W := by
    rw [isPolyadRegular_one_iff]; intro Q_W hQ_W hpos hge
    have hHKQ : (H_W ∩ polyadSupportedCliques P₁ j Q_W).image pull =
        H ∩ HypergraphComplex.partiteCliques P univ (Q_W.image pull) := by
      ext M_V; simp only [mem_image, mem_inter, H_W, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨M, ⟨h1, h2⟩, hEq⟩ ↦ hEq ▸ ⟨h1, (hcliques_iff Q_W M).mp h2⟩, fun ⟨h1, h2⟩ ↦ by
        rcases mem_image.mp ((hcliques_img Q_W).symm ▸ h2) with ⟨M, hM, rfl⟩
        exact ⟨M, ⟨h1, hM⟩, rfl⟩⟩
    have hc (S : Finset (Finset W)) : #(S.image pull) = #S := card_image_of_injective S hpull_inj
    rw [← hc (H_W ∩ _), hHKQ, ← hc (polyadSupportedCliques P₁ j Q_W), hcliques_img]
    exact hreg (Q_W.image pull) (fun _ hf ↦
        let ⟨e, he, hEq⟩ := mem_image.mp hf; hEq ▸ (mem_filter.mp (hQ_W he)).2)
      (by rwa [← hcliques_img, hc]) (by rwa [← hK_G_eq, ← hcliques_img, hc, hc])
  have hbox := rawBoxSum_le_of_isPolyadRegular hj (mem_powersetCard.mpr ⟨Subset.rfl, by
    rw [show P₁.parts = univ.image liftPart from rfl, card_image_of_injective _ hlift_inj,
      card_univ, Fintype.card_fin]⟩) eI hδ hd0 hd1 (fun M hM ↦ by
    have hcr := (hcross_W M).mp (mem_polyadSupportedCliques.mp hM).2
    refine mem_partCrossEdges.mpr ⟨mem_powersetCard.mpr ⟨fun w _ ↦
      let ⟨i, _, hwi⟩ := mem_biUnion.mp w.2
      mem_biUnion.mpr ⟨liftPart i, mem_image_of_mem _ (mem_univ i),
        mem_filter.mpr ⟨mem_univ _, hwi⟩⟩, hcr.1⟩,
      fun _ hA ↦ let ⟨i, _, hi⟩ := mem_image.mp hA; hi ▸ hcr.2 i⟩) hreg_W
  let φ : ∀ i : Fin j, {v : V // v ∈ P i} ≃ {w : W // w ∈ (eI i).1} := fun i ↦
    { toFun := fun v ↦
        ⟨⟨v.1, mem_biUnion.mpr ⟨i, mem_univ i, v.2⟩⟩, mem_filter.mpr ⟨mem_univ _, v.2⟩⟩
      invFun := fun w ↦ ⟨w.1.1, (mem_filter.mp w.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hf_eq : centeredPartiteTensor P H G d = fun x ↦
      (if (univ.image fun i ↦ (φ i (x i)).1) ∈ polyadSupportedCliques P₁ j G_W then
        (if (univ.image fun i ↦ (φ i (x i)).1) ∈ H_W then 1 else 0) - d else 0) := funext fun x ↦ by
    have hpe : pull (univ.image fun i ↦ (φ i (x i)).1) = univ.image fun i ↦ (x i).1 := by
      ext v; simp [pull, φ]
    have hmemK : (univ.image fun i ↦ (φ i (x i)).1) ∈ polyadSupportedCliques P₁ j G_W ↔
        (univ.image fun i ↦ (x i).1) ∈ HypergraphComplex.partiteCliques P univ G := by
      rw [← hK_G_eq, mem_image]
      exact ⟨fun h ↦ ⟨_, h, hpe⟩, fun ⟨_, hM, hEq⟩ ↦ hpull_inj (hEq.trans hpe.symm) ▸ hM⟩
    simp only [centeredPartiteTensor_apply, tupleImage_mem_supported_iff hdisj, hmemK, H_W,
      mem_filter, mem_univ, true_and, hpe]
  rw [hf_eq, rawBoxSum_comp_equiv φ (fun y : ∀ i : Fin j, {w : W // w ∈ (eI i).1} ↦
    if (univ.image fun i ↦ (y i).1) ∈ polyadSupportedCliques P₁ j G_W then
      (if (univ.image fun i ↦ (y i).1) ∈ H_W then 1 else 0) - d else 0)]
  simpa only [show ∀ i : Fin j, (Fintype.card {w : W // w ∈ (eI i).1} : ℝ) = (#(P i) : ℝ) from
    fun i ↦ by rw [← Fintype.card_congr (φ i), Fintype.card_coe]] using hbox

/-- Forward bound from `(δ, d, 1)`-polyadic regularity to
`rawBoxSum (centeredPartiteTensor P H G d)`. -/
theorem rawBoxSum_centeredPartiteTensor_le {j : ℕ} (hj : 1 ≤ j) {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {H G : Finset (Finset V)}
    (hcross : supportedCliques (univ.biUnion P) (j - 1) j G ⊆
      HypergraphComplex.partiteCliques P univ G)
    (hreg : IsPolyadicRegular (univ.biUnion P) j δ d 1 H G) :
    rawBoxSum (centeredPartiteTensor P H G d) ≤
      (2 : ℝ) ^ j * δ * (∏ i : Fin j, (#(P i) : ℝ)) ^ 2 :=
  rawBoxSum_centeredPartiteTensor_le_of_partiteReg hj hdisj hδ hd0 hd1 fun Q hQ hpos hge ↦ by
    have hreg' := (isPolyadicRegular_iff.mp hreg) (fun _ ↦ Q) (fun _ ↦ hQ)
    rw [tupleSupportedCliques_const le_rfl, tupleRelativeDensity_const le_rfl, relativeDensity_def,
      supportedCliques_eq_partiteCliques_of_subset hcross Subset.rfl,
      supportedCliques_eq_partiteCliques_of_subset hcross hQ] at hreg'
    exact hreg' hpos hge

/-- Forward bound from `J.IsPartitePolyadicRegular P S hS δ d 1` directly to `rawBoxSum`. -/
theorem rawBoxSum_centeredPartiteTensor_le_of_isPartitePolyadicRegular {k ℓ : ℕ}
    {J : HypergraphComplex k V} {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {S : Finset (Fin ℓ)} (hS1 : 1 ≤ #S) (hS : #S ≤ k) (eS : Fin #S ≃ S)
    {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hreg : J.IsPartitePolyadicRegular P S hS δ d 1) :
    rawBoxSum (centeredPartiteTensor (fun i ↦ P (eS i).1) (J.faces #S hS)
      (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) d) ≤
      (2 : ℝ) ^ #S * δ * (∏ i : Fin #S, (#(P (eS i).1) : ℝ)) ^ 2 :=
  rawBoxSum_centeredPartiteTensor_le_of_partiteReg hS1
    (fun _ _ hne ↦ hdisj fun h ↦ hne (eS.injective (Subtype.ext h))) hδ hd0 hd1
    fun Q hQ hpos hge ↦ by
      have hreg' := (HypergraphComplex.isPartitePolyadicRegular_iff.mp hreg) (fun _ ↦ Q) fun _ ↦ hQ
      rw [show (univ.biUnion fun _ : Fin 1 ↦ HypergraphComplex.partiteCliques P S Q) =
          HypergraphComplex.partiteCliques P S Q by ext M; simp,
        show J.partiteSupportedCliques P S hS = HypergraphComplex.partiteCliques
          (fun i ↦ P (eS i).1) univ (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) by
          rw [partiteCliques_reindex eS]; ext M
          simp only [HypergraphComplex.mem_partiteSupportedCliques,
            HypergraphComplex.mem_partiteCliques], ← partiteCliques_reindex eS Q] at hreg'
      exact hreg' hpos hge

/-- Quantitative Gowers–Cauchy–Schwarz discrepancy bound on `partiteCliques P univ Q` in terms of
`rawBoxSum (centeredPartiteTensor P H G d)` for any `1 ≤ j` and `Q ⊆ G`. -/
theorem abs_card_inter_partiteCliques_sub_mul_pow_le_rawBoxSum {j : ℕ} (hj : 1 ≤ j)
    {P : Fin j → Finset V} (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    (H G Q : Finset (Finset V)) (hQ : Q ⊆ G) (d : ℝ) :
    |(#(H ∩ HypergraphComplex.partiteCliques P univ Q) : ℝ) -
      d * (#(HypergraphComplex.partiteCliques P univ Q) : ℝ)| ^ (2 ^ j) ≤
      (∏ i : Fin j, (#(P i) : ℝ)) ^ (2 ^ j - 2) * rawBoxSum (centeredPartiteTensor P H G d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let toEdge (x : ∀ i : Fin (m + 1), {v : V // v ∈ P i}) : Finset V := univ.image fun i ↦ (x i).1
  let g (k : Fin (m + 1)) (x : ∀ i : Fin (m + 1), {v : V // v ∈ P i}) : ℝ :=
    if (toEdge x).erase (x k).1 ∈ Q then 1 else 0
  have herase : ∀ k x, (toEdge x).erase (x k).1 = (univ.erase k).image fun i ↦ (x i).1 :=
    fun k x ↦ by
      ext v; simp only [toEdge, mem_erase, mem_image, mem_univ, true_and, and_true]
      exact ⟨fun ⟨hne, ⟨i, hi⟩⟩ ↦ ⟨i, fun h ↦ hne (h ▸ hi.symm), hi⟩, fun ⟨i, hne, hi⟩ ↦
        ⟨fun hEq ↦ Finset.disjoint_left.mp (hdisj hne) (x i).2 ((hi.trans hEq) ▸ (x k).2), ⟨i, hi⟩⟩⟩
  have hmemQ : ∀ x, toEdge x ∈ HypergraphComplex.partiteCliques P univ Q ↔
      ∀ k : Fin (m + 1), (toEdge x).erase (x k).1 ∈ Q := fun x ↦ by
    have htr := tupleImage_transversal hdisj x univ
    simp only [card_univ, Fintype.card_fin, mem_univ, forall_true_left] at htr
    have hcard : #(toEdge x) = m + 1 := (mem_powersetCard.mp htr.1).2
    rw [HypergraphComplex.mem_partiteCliques]
    simp only [card_univ, Fintype.card_fin, mem_univ, forall_true_left]
    refine ⟨fun hsub k ↦ hsub.2.2 (mem_powersetCard.mpr ⟨erase_subset _ _,
        by rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ k)), hcard]⟩),
      fun hall ↦ ⟨htr.1, htr.2, fun f hf ↦ ?_⟩⟩
    obtain ⟨v, hv⟩ : (toEdge x \ f).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (mem_powersetCard.mp hf).1, hcard,
        (mem_powersetCard.mp hf).2]; omega
    rcases mem_image.mp (mem_sdiff.mp hv).1 with ⟨k, _, rfl⟩
    exact (eq_of_subset_of_card_le (subset_erase.mpr ⟨(mem_powersetCard.mp hf).1,
      (mem_sdiff.mp hv).2⟩) (by rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ k)), hcard,
        (mem_powersetCard.mp hf).2])) ▸ hall k
  have hprod : ∀ x, centeredPartiteTensor P H G d x * ∏ k : Fin (m + 1), g k x =
      (if toEdge x ∈ H ∩ HypergraphComplex.partiteCliques P univ Q then (1 : ℝ) else 0) -
        d * (if toEdge x ∈ HypergraphComplex.partiteCliques P univ Q then (1 : ℝ) else 0) :=
    fun x ↦ by
      simp only [centeredPartiteTensor_apply, tupleImage_mem_supported_iff hdisj]
      by_cases hxQ : toEdge x ∈ HypergraphComplex.partiteCliques P univ Q
      · have hxG := HypergraphComplex.PolyadicCounting.partiteCliques_mono hQ hxQ
        have hg1 : (∏ k, g k x) = 1 := prod_eq_one fun k _ ↦ by simp [g, (hmemQ x).mp hxQ k]
        by_cases hxH : toEdge x ∈ H <;> simp [toEdge, hxQ, hxG, hxH, hg1]
      · have ⟨k, hk⟩ : ∃ k, (toEdge x).erase (x k).1 ∉ Q := by
          by_contra hall; push Not at hall; exact hxQ ((hmemQ x).mpr hall)
        have hg0 : (∏ r : Fin (m + 1), g r x) = 0 := prod_eq_zero (mem_univ k) (by simp [g, hk])
        simp [toEdge, hxQ, hg0]
  have hite : ∀ T ⊆ HypergraphComplex.partiteCliques P univ Q,
      (∑ x : ∀ i : Fin (m + 1), {v : V // v ∈ P i}, if toEdge x ∈ T then (1 : ℝ) else 0) =
        (#T : ℝ) := fun T hT ↦ by
    rw [sum_boole]; congr 1
    refine card_bij (fun x _ ↦ toEdge x) (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ tupleImage_injective hdisj h) fun M hM ↦ ?_
    rcases HypergraphComplex.mem_partiteCliques.mp (hT hM) with ⟨hMp, hcross, _⟩
    simp only [card_univ, Fintype.card_fin, mem_univ, forall_true_left] at hMp hcross
    obtain ⟨x, rfl⟩ := tupleImage_surj hMp hcross; exact ⟨x, mem_filter.mpr ⟨mem_univ _, hM⟩, rfl⟩
  have hgcs := abs_sum_mul_prod_pow_le_rawBoxSum (centeredPartiteTensor P H G d) g
    (fun k x y hxy ↦ by
      dsimp only [g]; rw [herase k x, herase k y,
        image_congr fun i hi ↦ congrArg Subtype.val (hxy i (mem_erase.mp hi).1)])
    fun k x ↦ by dsimp only [g]; split_ifs <;> norm_num
  simp_rw [hprod, sum_sub_distrib, ← mul_sum, hite _ inter_subset_right, hite _ Subset.rfl] at hgcs
  simpa only [Fintype.card_coe] using hgcs

/-- Quantitative Gowers–Cauchy–Schwarz discrepancy bound on
`supportedCliques (univ.biUnion P) (j - 1) j Q` in terms of `rawBoxSum`. -/
theorem abs_card_inter_sub_mul_pow_le_rawBoxSum {j : ℕ} (hj : 1 ≤ j)
    {P : Fin j → Finset V} (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    (H G Q : Finset (Finset V)) (hQ : Q ⊆ G)
    (hcross : supportedCliques (univ.biUnion P) (j - 1) j G ⊆
      HypergraphComplex.partiteCliques P univ G) (d : ℝ) :
    |(#(H ∩ supportedCliques (univ.biUnion P) (j - 1) j Q) : ℝ) -
      d * (#(supportedCliques (univ.biUnion P) (j - 1) j Q) : ℝ)| ^ (2 ^ j) ≤
      (∏ i : Fin j, (#(P i) : ℝ)) ^ (2 ^ j - 2) * rawBoxSum (centeredPartiteTensor P H G d) :=
  supportedCliques_eq_partiteCliques_of_subset hcross hQ ▸
    abs_card_inter_partiteCliques_sub_mul_pow_le_rawBoxSum hj hdisj H G Q hQ d

private lemma pow_two_sub_two_add_two {m : ℕ} (hm : 1 ≤ m) : 2 ^ m - 2 + 2 = 2 ^ m := by
  have : 2 ≤ 2 ^ m := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) hm; omega

private lemma abs_div_sub_le_of_pow_rawBoxSum {j : ℕ} (hj : 1 ≤ j)
    {mHQ mQ mG N ε d c η B : ℝ} (hN0 : 0 ≤ N) (hε : 0 < ε) (hc : 0 < c)
    (hη : η ≤ (ε ^ 2 * c) ^ (2 ^ j)) (hmQ : 0 < mQ) (hG : c * N ≤ mG) (hge : ε * mG ≤ mQ)
    (hbox : B ≤ η * N ^ 2) (hpow : |mHQ - d * mQ| ^ (2 ^ j) ≤ N ^ (2 ^ j - 2) * B) :
    |mHQ / mQ - d| ≤ ε := by
  have habs : |mHQ - d * mQ| ≤ ε ^ 2 * c * N :=
    le_of_pow_le_pow_left₀ (n := 2 ^ j) (pow_ne_zero j (by norm_num)) (by positivity) <|
      (hpow.trans (mul_le_mul_of_nonneg_left hbox (pow_nonneg hN0 _))).trans <|
        (by rw [← mul_assoc, mul_comm (N ^ (2 ^ j - 2)) η, mul_assoc, ← pow_add,
          pow_two_sub_two_add_two hj] : N ^ (2 ^ j - 2) * (η * N ^ 2) = η * N ^ (2 ^ j)) ▸
        (mul_le_mul_of_nonneg_right hη (pow_nonneg hN0 _)).trans_eq (mul_pow _ _ _).symm
  rw [show mHQ / mQ - d = (mHQ - d * mQ) / mQ by rw [sub_div, mul_div_cancel_right₀ _ hmQ.ne'],
    abs_div, abs_of_pos hmQ, div_le_iff₀ hmQ]
  exact habs.trans <| (by linarith : ε ^ 2 * c * N ≤ ε * (ε * (c * N))).trans <|
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hG hε.le).trans hge) hε.le

/-- Quantitative converse from `rawBoxSum` to `(ε, d, 1)`-polyadic regularity on
`univ.biUnion P`. -/
theorem isPolyadicRegular_of_rawBoxSum {j : ℕ} (hj : 1 ≤ j) {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {H G : Finset (Finset V)} {ε d c η : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hη : η ≤ (ε ^ 2 * c) ^ (2 ^ j))
    (hcross : supportedCliques (univ.biUnion P) (j - 1) j G ⊆
      HypergraphComplex.partiteCliques P univ G)
    (hbox : rawBoxSum (centeredPartiteTensor P H G d) ≤ η * (∏ i : Fin j, (#(P i) : ℝ)) ^ 2)
    (hG : c * (∏ i : Fin j, (#(P i) : ℝ)) ≤
      (#(supportedCliques (univ.biUnion P) (j - 1) j G) : ℝ)) :
    IsPolyadicRegular (univ.biUnion P) j ε d 1 H G :=
  isPolyadicRegular_iff.mpr fun Q hQ hpos hge ↦ by
    have hcQ : Q = fun _ ↦ Q 0 := funext fun s ↦ congrArg Q (Fin.ext (by omega))
    rw [hcQ, tupleSupportedCliques_const le_rfl] at hpos hge
    rw [hcQ, tupleRelativeDensity_const le_rfl, relativeDensity_def]
    exact abs_div_sub_le_of_pow_rawBoxSum hj (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      hε hc hη (Nat.cast_pos.mpr hpos) hG hge hbox
      (abs_card_inter_sub_mul_pow_le_rawBoxSum hj hdisj H G (Q 0) (hQ 0) hcross d)

/-- Quantitative converse from `rawBoxSum` to `(ε, d, 1)`-polyadic regularity for `3 ≤ j` when
every `(j - 1)`-edge of `G` is crossing across `P`. -/
theorem isPolyadicRegular_of_rawBoxSum_of_crossing {j : ℕ} (hj : 3 ≤ j) {P : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {H G : Finset (Finset V)} {ε d c η : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hη : η ≤ (ε ^ 2 * c) ^ (2 ^ j))
    (hGcross : ∀ e ∈ G, ∀ i : Fin j, #(e ∩ P i) ≤ 1)
    (hbox : rawBoxSum (centeredPartiteTensor P H G d) ≤ η * (∏ i : Fin j, (#(P i) : ℝ)) ^ 2)
    (hG : c * (∏ i : Fin j, (#(P i) : ℝ)) ≤
      (#(supportedCliques (univ.biUnion P) (j - 1) j G) : ℝ)) :
    IsPolyadicRegular (univ.biUnion P) j ε d 1 H G :=
  isPolyadicRegular_of_rawBoxSum (by omega) hdisj hε hc hη
    (supportedCliques_subset_partiteCliques_of_crossing hj hdisj hGcross) hbox hG

/-- Quantitative converse from `rawBoxSum` directly to `J.IsPartitePolyadicRegular P S hS ε d 1`
for any `1 ≤ #S ≤ k` (including `#S = 2`). -/
theorem isPartitePolyadicRegular_of_rawBoxSum {k ℓ : ℕ}
    {J : HypergraphComplex k V} {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {S : Finset (Fin ℓ)} (hS1 : 1 ≤ #S) (hS : #S ≤ k) (eS : Fin #S ≃ S)
    {ε d c η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hη : η ≤ (ε ^ 2 * c) ^ (2 ^ #S))
    (hbox : rawBoxSum (centeredPartiteTensor (fun i ↦ P (eS i).1) (J.faces #S hS)
      (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) d) ≤
        η * (∏ i : Fin #S, (#(P (eS i).1) : ℝ)) ^ 2)
    (hK : c * (∏ i : Fin #S, (#(P (eS i).1) : ℝ)) ≤ (#(J.partiteSupportedCliques P S hS) : ℝ)) :
    J.IsPartitePolyadicRegular P S hS ε d 1 :=
  HypergraphComplex.isPartitePolyadicRegular_iff.mpr fun Q hQ hpos hge ↦ by
    have hbiUQ : (univ.biUnion fun s : Fin 1 ↦ HypergraphComplex.partiteCliques P S (Q s)) =
        HypergraphComplex.partiteCliques (fun i ↦ P (eS i).1) univ (Q 0) := by
      rw [partiteCliques_reindex eS (Q 0)]; ext M; simp
    rw [hbiUQ] at hpos hge ⊢
    exact abs_div_sub_le_of_pow_rawBoxSum hS1 (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      hε hc hη (Nat.cast_pos.mpr hpos) hK hge hbox
      (abs_card_inter_partiteCliques_sub_mul_pow_le_rawBoxSum hS1
        (fun _ _ hne ↦ hdisj fun h ↦ hne (eS.injective (Subtype.ext h))) _ _ (Q 0) (hQ 0) d)

end PartiteTensorBoxNorm

/-! ### Arbitrary-part-size `r = 1` Kohayakawa–Rödl–Skokan simplex counting -/

namespace HypergraphComplex

section SimplexCounting

variable {V : Type*} [DecidableEq V]

/-- Transversal `ℓ`-simplices of `J : HypergraphComplex k V` across `P : Fin ℓ → Finset V`. -/
def simplexCliques {k ℓ : ℕ} (J : HypergraphComplex k V) (P : Fin ℓ → Finset V) :
    Finset (Finset V) :=
  ((univ.biUnion P).powersetCard ℓ).filter fun M ↦
    (∀ i : Fin ℓ, #(M ∩ P i) = 1) ∧ M.powersetCard k ⊆ J.faces k le_rfl

/-- Definitional equality unfolding `J.simplexCliques P`. -/
lemma simplexCliques_def {k ℓ : ℕ} (J : HypergraphComplex k V) (P : Fin ℓ → Finset V) :
    J.simplexCliques P = ((univ.biUnion P).powersetCard ℓ).filter fun M ↦
      (∀ i : Fin ℓ, #(M ∩ P i) = 1) ∧ M.powersetCard k ⊆ J.faces k le_rfl := by rfl

/-- Membership characterization for `J.simplexCliques P`. -/
@[simp, grind =] lemma mem_simplexCliques {k ℓ : ℕ} {J : HypergraphComplex k V}
    {P : Fin ℓ → Finset V} {M : Finset V} :
    M ∈ J.simplexCliques P ↔ M ∈ (univ.biUnion P).powersetCard ℓ ∧
      (∀ i : Fin ℓ, #(M ∩ P i) = 1) ∧ M.powersetCard k ⊆ J.faces k le_rfl := by
  simp [simplexCliques]

/-- When `ℓ = k + 1`, `J.simplexCliques P` coincides with `partiteCliques P univ (J.faces k _)`. -/
lemma simplexCliques_eq_partiteCliques_univ {k : ℕ} (J : HypergraphComplex k V)
    (P : Fin (k + 1) → Finset V) :
    J.simplexCliques P = partiteCliques P univ (J.faces k le_rfl) := by
  ext M; simp [mem_simplexCliques, mem_partiteCliques]

private lemma card_simplexCliques_eq_sum {k ℓ : ℕ} (J : HypergraphComplex k V)
    {P : Fin ℓ → Finset V} (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    (#(J.simplexCliques P) : ℝ) = ∑ x : ∀ i : Fin ℓ, {v : V // v ∈ P i},
      if ∀ S ∈ (univ : Finset (Fin ℓ)).powersetCard k,
          (S.image fun i ↦ (x i).1) ∈ J.faces k le_rfl then (1 : ℝ) else 0 := by
  rw [sum_boole]; congr 1; symm
  refine card_bij (fun x _ ↦ univ.image fun i ↦ (x i).1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ tupleImage_injective hdisj h) fun M hM ↦ ?_
  · have htr := tupleImage_transversal hdisj x univ
    simp only [card_univ, Fintype.card_fin, mem_univ, forall_true_left] at htr
    refine mem_simplexCliques.mpr ⟨htr.1, htr.2, fun g hg ↦ ?_⟩
    have hSg := filter_image_eq (mem_powersetCard.mp hg).1; rw [← hSg]
    exact (mem_filter.mp hx).2 _ (mem_powersetCard.mpr ⟨subset_univ _,
      by rw [← card_image_of_injective _ (tupleVal_injective hdisj x), hSg,
        (mem_powersetCard.mp hg).2]⟩)
  · rcases mem_simplexCliques.mp hM with ⟨hMp, hcross, hsub⟩
    obtain ⟨x, hx⟩ := tupleImage_surj hMp hcross
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, fun S hS ↦ hsub (mem_powersetCard.mpr
      ⟨hx ▸ image_subset_image (subset_univ S),
        by rw [card_image_of_injective S (tupleVal_injective hdisj x),
          (mem_powersetCard.mp hS).2]⟩)⟩, hx⟩

/-- For pairwise disjoint parts `P`, `#(J.simplexCliques P)` equals the number of canonical partite
copies of the complete `k`-uniform hypergraph on `Fin ℓ`. -/
theorem card_simplexCliques_eq_card_canonicalPartiteCopies {k ℓ : ℕ}
    (J : HypergraphComplex k V) {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    #(J.simplexCliques P) =
      #(J.canonicalPartiteCopies P (UniformHypergraph.complete k (Fin ℓ))) := by
  have hsum := card_simplexCliques_eq_sum J hdisj; rw [sum_boole] at hsum
  rw [show #(J.simplexCliques P) = #(univ.filter fun x : ∀ i : Fin ℓ, {v : V // v ∈ P i} ↦
      ∀ S ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        (S.image fun i ↦ (x i).1) ∈ J.faces k le_rfl) by exact_mod_cast hsum]
  refine card_bij (fun x _ i ↦ (x i).1) (fun x hx ↦ mem_canonicalPartiteCopies.mpr
      ⟨fun i ↦ (x i).2, fun S hS ↦ (mem_filter.mp hx).2 S (mem_powersetCard.mpr
        ⟨subset_univ S, UniformHypergraph.mem_edges_complete.mp hS⟩)⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
    fun v hv ↦ ⟨fun i ↦ ⟨v i, (mem_canonicalPartiteCopies.mp hv).1 i⟩, mem_filter.mpr ⟨mem_univ _,
      fun S hS ↦ (mem_canonicalPartiteCopies.mp hv).2 S
        (UniformHypergraph.mem_edges_complete.mpr (mem_powersetCard.mp hS).2)⟩, rfl⟩

private def truncateComplex {k : ℕ} (J : HypergraphComplex (k + 1) V) : HypergraphComplex k V where
  faces j hj := J.faces j (hj.trans (Nat.le_succ k))
  face_card j hj := J.face_card j (hj.trans (Nat.le_succ k))
  down_closed j hj s hs t hts htk :=
    J.down_closed j (hj.trans (Nat.le_succ k)) s hs t hts (htk.trans (Nat.le_succ k))
  empty_mem := J.empty_mem

private def partialSimplexSum {k ℓ : ℕ} (J : HypergraphComplex (k + 1) V)
    (P : Fin ℓ → Finset V) (E : Finset (Finset (Fin ℓ))) : ℝ :=
  ∑ x : ∀ i : Fin ℓ, {v : V // v ∈ P i},
    (if ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        (T.image fun i ↦ (x i).1) ∈ J.faces k (Nat.le_succ k) then (1 : ℝ) else 0) *
    ∏ S ∈ E, if (S.image fun i ↦ (x i).1) ∈ J.faces (k + 1) le_rfl then (1 : ℝ) else 0

private lemma partialSimplexSum_full {k ℓ : ℕ} (hkℓ : k + 1 ≤ ℓ)
    (J : HypergraphComplex (k + 1) V) {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    partialSimplexSum J P ((univ : Finset (Fin ℓ)).powersetCard (k + 1)) =
      (#(J.simplexCliques P) : ℝ) := by
  rw [partialSimplexSum, card_simplexCliques_eq_sum J hdisj]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hall : ∀ S ∈ (univ : Finset (Fin ℓ)).powersetCard (k + 1),
      (S.image fun i ↦ (x i).1) ∈ J.faces (k + 1) le_rfl
  · have hlow : ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        (T.image fun i ↦ (x i).1) ∈ J.faces k (Nat.le_succ k) := fun T hT ↦ by
      have hTc := (mem_powersetCard.mp hT).2
      obtain ⟨i₀, hi₀⟩ : (univ \ T).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTc]
        omega
      have hcardT : #(T.image fun i ↦ (x i).1) = k := by
        rw [card_image_of_injective T (tupleVal_injective hdisj x), hTc]
      have hdown := J.down_closed (k + 1) le_rfl _ (hall _ (mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_insert_of_notMem (mem_sdiff.mp hi₀).2, hTc]⟩))
        (T.image fun i ↦ (x i).1) (image_subset_image (subset_insert i₀ T)) (by omega)
      rwa [PolyadicCounting.faces_eq_of_eq J hcardT] at hdown
    rw [ite_eq_left hlow, ite_eq_left hall, prod_eq_one fun S hS ↦ ite_eq_left (hall S hS), mul_one]
  · have hnot := hall; push Not at hnot; obtain ⟨S, hS, hSnot⟩ := hnot
    rw [ite_eq_right hall, prod_eq_zero hS (ite_eq_right hSnot), mul_zero]

private lemma rawBoxSum_le_of_reg_eq {k ℓ j : ℕ} {J : HypergraphComplex k V}
    {P : Fin ℓ → Finset V} (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {S : Finset (Fin ℓ)} (hj : 1 ≤ j) (hSc : #S = j) (hjk : j ≤ k) (eS : Fin j ≃ S)
    {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hreg : J.IsPartitePolyadicRegular P S (hSc.le.trans hjk) δ d 1) :
    rawBoxSum (centeredPartiteTensor (fun i ↦ P (eS i).1) (J.faces j hjk)
      (J.faces (j - 1) ((Nat.sub_le j 1).trans hjk)) d) ≤
      (2 : ℝ) ^ j * δ * (∏ i : Fin j, (#(P (eS i).1) : ℝ)) ^ 2 := by
  subst hSc; exact rawBoxSum_centeredPartiteTensor_le_of_isPartitePolyadicRegular hdisj hj hjk eS
    hδ hd0 hd1 hreg

private lemma abs_partialSimplexSum_insert_sub_le {k ℓ : ℕ}
    (J : HypergraphComplex (k + 1) V) {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {E : Finset (Finset (Fin ℓ))} (hE : E ⊆ (univ : Finset (Fin ℓ)).powersetCard (k + 1))
    {S : Finset (Fin ℓ)} (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard (k + 1)) (hSE : S ∉ E)
    {ε dS : ℝ} (hε : 0 ≤ ε) (hd0 : 0 ≤ dS) (hd1 : dS ≤ 1)
    (hreg : J.IsPartitePolyadicRegular P S (mem_powersetCard.mp hS).2.le ε dS 1) :
    |partialSimplexSum J P (insert S E) - dS * partialSimplexSum J P E| ≤
      ((2 : ℝ) ^ (k + 1) * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) * ∏ i : Fin ℓ, (#(P i) : ℝ) := by
  classical
  have hSc : #S = k + 1 := (mem_powersetCard.mp hS).2
  let eS : Fin (k + 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).symm
  set P_S : Fin (k + 1) → Finset V := fun a ↦ P (eS a).1
  have hdisj_S : Pairwise fun a b : Fin (k + 1) ↦ Disjoint (P_S a) (P_S b) :=
    fun _ _ hne ↦ hdisj (fun h ↦ hne (eS.injective (Subtype.ext h)))
  let β := ∀ b : {i : Fin ℓ // i ∉ S}, {v : V // v ∈ P b.1}
  let split : (∀ a : Fin (k + 1), {v : V // v ∈ P_S a}) × β ≃ ∀ i : Fin ℓ, {v : V // v ∈ P i} :=
    { toFun := fun p i ↦ if hi : i ∈ S then
        ⟨(p.1 (eS.symm ⟨i, hi⟩)).1, by simpa [P_S] using (p.1 (eS.symm ⟨i, hi⟩)).2⟩ else p.2 ⟨i, hi⟩
      invFun := fun x ↦ (fun a ↦ x (eS a).1, fun b ↦ x b.1)
      left_inv := fun ⟨u, _⟩ ↦ Prod.ext (funext fun a ↦ Subtype.ext <| by
          simp only [(eS a).2, dite_true]; exact congrArg (fun r ↦ (u r).1) (eS.symm_apply_apply a))
        (funext fun b ↦ Subtype.ext (by simp [b.2]))
      right_inv := fun x ↦ funext fun i ↦ if hi : i ∈ S then Subtype.ext <| by
          simp only [hi, dite_true]; exact congrArg (fun p : S ↦ (x p.1).1) (eS.apply_symm_apply _)
        else by simp [hi] }
  let miss (A : Finset (Fin ℓ)) : Fin (k + 1) :=
    if h : ∃ a : Fin (k + 1), (eS a).1 ∉ A then h.choose else 0
  have hmiss : ∀ {A : Finset (Fin ℓ)}, ¬ S ⊆ A → (eS (miss A)).1 ∉ A := fun {A} hnot ↦ by
    obtain ⟨i, hiS, hiA⟩ := not_subset.mp hnot
    have hex : ∃ a, (eS a).1 ∉ A := ⟨eS.symm ⟨i, hiS⟩, by simpa using hiA⟩
    simp only [miss, hex, dite_true]; exact hex.choose_spec
  let f := centeredPartiteTensor P_S (J.faces (k + 1) le_rfl) (J.faces k (Nat.le_succ k)) dS
  let g (w : β) (a : Fin (k + 1)) (u : ∀ r : Fin (k + 1), {v : V // v ∈ P_S r}) : ℝ :=
    (∏ T ∈ (((univ : Finset (Fin ℓ)).powersetCard k).filter fun T ↦ ¬ T ⊆ S).filter (miss · = a),
      if (T.image fun i ↦ (split (u, w) i).1) ∈ J.faces k (Nat.le_succ k) then (1 : ℝ) else 0) *
    (∏ S' ∈ E.filter (miss · = a),
      if (S'.image fun i ↦ (split (u, w) i).1) ∈ J.faces (k + 1) le_rfl then (1 : ℝ) else 0)
  have hsplit_S : ∀ u w, (S.image fun i ↦ (split (u, w) i).1) = univ.image fun a ↦ (u a).1 :=
    fun u w ↦ by
      ext v; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨eS.symm ⟨i, hi⟩, by simpa [split, hi] using hEq⟩,
        fun ⟨a, hEq⟩ ↦ ⟨(eS a).1, (eS a).2, by
          simp only [split, Equiv.coe_fn_mk, (eS a).2, dite_true]
          exact (congrArg (fun r ↦ (u r).1) (eS.symm_apply_apply a)).trans hEq⟩⟩
  have hlow_S : ∀ u w, (univ.image fun a ↦ (u a).1) ∈
        supportedCliques (univ.biUnion P_S) k (k + 1) (J.faces k (Nat.le_succ k)) ↔
      ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k, T ⊆ S →
        (T.image fun i ↦ (split (u, w) i).1) ∈ J.faces k (Nat.le_succ k) := fun u w ↦ by
    have hvinj := tupleVal_injective hdisj (split (u, w))
    have htr := (tupleImage_transversal hdisj_S u univ).1
    simp only [card_univ, Fintype.card_fin] at htr; simp only [mem_supportedCliques, htr, true_and]
    refine ⟨fun hsub T hT hTS ↦ hsub (mem_powersetCard.mpr
        ⟨by rw [← hsplit_S u w]; exact image_subset_image hTS,
          by rw [card_image_of_injective T hvinj, (mem_powersetCard.mp hT).2]⟩), fun hall g hg ↦ ?_⟩
    have hTg := filter_image_eq (hsplit_S u w ▸ (mem_powersetCard.mp hg).1); rw [← hTg]
    exact hall _ (mem_powersetCard.mpr ⟨subset_univ _,
      by rw [← card_image_of_injective _ hvinj, hTg, (mem_powersetCard.mp hg).2]⟩)
      (filter_subset _ _)
  have hprod_g : ∀ w u, (∏ a : Fin (k + 1), g w a u) =
      (if ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k, ¬ T ⊆ S →
          (T.image fun i ↦ (split (u, w) i).1) ∈ J.faces k (Nat.le_succ k) then (1 : ℝ) else 0) *
      ∏ S' ∈ E, if (S'.image fun i ↦ (split (u, w) i).1) ∈ J.faces (k + 1) le_rfl
        then (1 : ℝ) else 0 := fun w u ↦ by
    simp only [g, prod_mul_distrib]; congr 1
    · rw [prod_fiberwise_of_maps_to (fun _ _ ↦ mem_univ (miss _))]
      by_cases hall : ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k, ¬ T ⊆ S →
          (T.image fun i ↦ (split (u, w) i).1) ∈ J.faces k (Nat.le_succ k)
      · rw [ite_eq_left hall]
        exact prod_eq_one fun T hT ↦ let ⟨h1, h2⟩ := mem_filter.mp hT; ite_eq_left (hall T h1 h2)
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨T, hT1, hT2, hTnot⟩ := hall
        exact prod_eq_zero (mem_filter.mpr ⟨hT1, hT2⟩) (ite_eq_right hTnot)
    · exact prod_fiberwise_of_maps_to (fun _ _ ↦ mem_univ (miss _)) _
  have hdiff : partialSimplexSum J P (insert S E) - dS * partialSimplexSum J P E =
      ∑ w : β, ∑ u : ∀ a : Fin (k + 1), {v : V // v ∈ P_S a}, f u * ∏ a, g w a u := by
    rw [partialSimplexSum, partialSimplexSum, mul_sum, ← sum_sub_distrib,
      ← Equiv.sum_comp split, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun w _ ↦ sum_congr rfl fun u _ ↦ ?_
    rw [prod_insert hSE, hprod_g w u]
    simp only [f, centeredPartiteTensor_apply, Nat.add_sub_cancel, hlow_S u w, hsplit_S u w]
    by_cases h1 : ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k, T ⊆ S →
        (T.image fun i ↦ (split (u, w) i).1) ∈ J.faces k (Nat.le_succ k)
    · by_cases h2 : ∀ T ∈ (univ : Finset (Fin ℓ)).powersetCard k, ¬ T ⊆ S →
          (T.image fun i ↦ (split (u, w) i).1) ∈ J.faces k (Nat.le_succ k)
      · rw [ite_eq_left (fun T hT ↦ if hTS : T ⊆ S then h1 T hT hTS else h2 T hT hTS),
          ite_eq_left h1, ite_eq_left h2, one_mul, one_mul]; ring
      · rw [ite_eq_right (fun h ↦ h2 fun T hT _ ↦ h T hT), ite_eq_left h1, ite_eq_right h2]; ring
    · rw [ite_eq_right (fun h ↦ h1 fun T hT _ ↦ h T hT), ite_eq_right h1]; ring
  have hinner : ∀ w : β, |∑ u, f u * ∏ a, g w a u| ≤
      ((2 : ℝ) ^ (k + 1) * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) *
        ∏ a : Fin (k + 1), (#(P_S a) : ℝ) := fun w ↦ by
    have hgcs := abs_sum_mul_prod_pow_le_rawBoxSum f (g w) (fun a u₁ u₂ hu ↦ by
        have himg : ∀ {A : Finset (Fin ℓ)}, (eS a).1 ∉ A →
            (A.image fun i ↦ (split (u₁, w) i).1) = A.image fun i ↦ (split (u₂, w) i).1 :=
          fun haA ↦ image_congr fun i hiA ↦ if hiS : i ∈ S then by
              simp only [split, Equiv.coe_fn_mk, hiS, dite_true]
              exact congrArg Subtype.val (hu _ fun h ↦ haA <|
                (show (eS a).1 = i by rw [← h, eS.apply_symm_apply]).symm ▸ hiA)
            else by simp only [split, Equiv.coe_fn_mk, hiS, dite_false]
        dsimp only [g]; congr 1
        · exact prod_congr rfl fun T hT ↦ by
            rw [himg ((mem_filter.mp hT).2 ▸ hmiss fun hsub ↦ by
              have := card_le_card hsub
              rw [hSc, (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hT).1).1).2] at this
              omega)]
        · exact prod_congr rfl fun S' hS' ↦ by
            have hS'E := (mem_filter.mp hS').1
            rw [himg ((mem_filter.mp hS').2 ▸ hmiss fun hsub ↦ hSE <|
              (eq_of_subset_of_card_le hsub
                (by rw [hSc, (mem_powersetCard.mp (hE hS'E)).2])).symm ▸ hS'E)])
      fun a u ↦ by
        dsimp only [g]; rw [abs_mul, abs_prod, abs_prod]
        exact (mul_le_mul
          (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num)
          (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num)
          (prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    simp only [Fintype.card_coe] at hgcs
    set N_S : ℝ := ∏ a : Fin (k + 1), (#(P_S a) : ℝ)
    have hN0 : 0 ≤ N_S := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    refine le_of_pow_le_pow_left₀ (n := 2 ^ (k + 1)) (pow_ne_zero _ (by norm_num))
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) hN0) ?_
    have hr : (((2 : ℝ) ^ (k + 1) * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1))) ^ (2 ^ (k + 1)) =
        (2 : ℝ) ^ (k + 1) * ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow, Nat.cast_ofNat,
        div_mul_cancel₀ _ (by positivity), Real.rpow_one]
    rw [mul_pow, hr]
    exact (hgcs.trans (mul_le_mul_of_nonneg_left
      (rawBoxSum_le_of_reg_eq hdisj (by omega) hSc le_rfl eS hε hd0 hd1 hreg)
      (pow_nonneg hN0 _))).trans_eq <| by
      rw [← mul_assoc, mul_comm (N_S ^ _), mul_assoc, ← pow_add,
        pow_two_sub_two_add_two (by omega : 1 ≤ k + 1)]
  rw [hdiff]
  refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun w _ ↦ hinner w).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (Fintype.card β : ℝ), mul_assoc]
  congr 1; rw [mul_comm,
    show (∏ a : Fin (k + 1), (#(P_S a) : ℝ)) =
        (Fintype.card (∀ a : Fin (k + 1), {v : V // v ∈ P_S a}) : ℝ) by
      rw [Fintype.card_pi, Nat.cast_prod]; exact prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe],
    ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr split, Fintype.card_pi, Nat.cast_prod]
  exact prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe]

private lemma abs_partialSimplexSum_sub_mul_empty_le {k ℓ : ℕ}
    (J : HypergraphComplex (k + 1) V) {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {ε : ℝ} (hε : 0 ≤ ε) {d : Finset (Fin ℓ) → ℝ}
    (hd : ∀ S ∈ (univ : Finset (Fin ℓ)).powersetCard (k + 1), 0 ≤ d S ∧ d S ≤ 1)
    (hreg : ∀ S (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard (k + 1)),
      J.IsPartitePolyadicRegular P S (mem_powersetCard.mp hS).2.le ε (d S) 1)
    (E : Finset (Finset (Fin ℓ))) (hE : E ⊆ (univ : Finset (Fin ℓ)).powersetCard (k + 1)) :
    |partialSimplexSum J P E - (∏ S ∈ E, d S) * partialSimplexSum J P ∅| ≤
      (#E : ℝ) * (((2 : ℝ) ^ (k + 1) * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) *
        ∏ i : Fin ℓ, (#(P i) : ℝ)) := by
  classical
  set η : ℝ := ((2 : ℝ) ^ (k + 1) * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) *
    ∏ i : Fin ℓ, (#(P i) : ℝ)
  have hη0 : 0 ≤ η := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  induction E using Finset.induction_on with
  | empty => simp
  | insert S E hSE ih =>
    have hS := hE (mem_insert_self S E); have hE' := (subset_insert S E).trans hE
    obtain ⟨hd0, hd1⟩ := hd S hS
    have hstep := abs_partialSimplexSum_insert_sub_le J hdisj hE' hS hSE hε hd0 hd1 (hreg S hS)
    have hih := ih hE'
    rw [prod_insert hSE, card_insert_of_notMem hSE, Nat.cast_add, Nat.cast_one]
    have htri : |partialSimplexSum J P (insert S E) -
          (d S * ∏ S' ∈ E, d S') * partialSimplexSum J P ∅| ≤ η + d S * ((#E : ℝ) * η) := by
      rw [show partialSimplexSum J P (insert S E) -
            (d S * ∏ S' ∈ E, d S') * partialSimplexSum J P ∅ =
          (partialSimplexSum J P (insert S E) - d S * partialSimplexSum J P E) +
            d S * (partialSimplexSum J P E - (∏ S' ∈ E, d S') * partialSimplexSum J P ∅) by ring]
      exact (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_of_nonneg hd0]; exact add_le_add hstep (mul_le_mul_of_nonneg_left hih hd0)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #E) hη0]

/-- **Arbitrary-part-size `r = 1` Kohayakawa–Rödl–Skokan Additive Simplex Counting Lemma**:
for every `1 ≤ k ≤ ℓ`, every `ℓ`-partite `k`-complex `J` on pairwise disjoint vertex parts
`P : Fin ℓ → Finset V` (with arbitrary part sizes and zero size threshold), every `ε ≥ 0`, and
every family of per-face densities `d S ∈ [0, 1]` for which every `j`-tuple of parts
(`2 ≤ j ≤ k`) is `(ε, d S, 1)`-partite-polyadic-regular, the number of transversal `ℓ`-simplices
differs from `(∏ i, #(P i)) * ∏ j ∈ Icc 2 k, ∏ S ∈ univ.powersetCard j, d S` by at most
`(∑ j ∈ Icc 2 k, (ℓ.choose j) * (2 ^ j * ε) ^ (1 / 2 ^ j)) * ∏ i, #(P i)`. -/
theorem abs_card_simplexCliques_sub_expected_le :
    ∀ {k ℓ : ℕ}, 1 ≤ k → k ≤ ℓ →
      ∀ {J : HypergraphComplex k V} {P : Fin ℓ → Finset V}, J.IsPartiteComplex P →
      ∀ {ε : ℝ}, 0 ≤ ε → ∀ {d : Finset (Fin ℓ) → ℝ},
      (∀ S : Finset (Fin ℓ), 2 ≤ #S → #S ≤ k → 0 ≤ d S ∧ d S ≤ 1) →
      (∀ j (hj : j ∈ Icc 2 k), ∀ S (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard j),
        J.IsPartitePolyadicRegular P S ((mem_powersetCard.mp hS).2.le.trans (mem_Icc.mp hj).2)
          ε (d S) 1) →
      |(#(J.simplexCliques P) : ℝ) -
        (∏ i : Fin ℓ, (#(P i) : ℝ)) *
          (∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S)| ≤
        (∑ j ∈ Icc 2 k,
          (ℓ.choose j : ℝ) * ((2 : ℝ) ^ j * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) *
        (∏ i : Fin ℓ, (#(P i) : ℝ))
  | 0, _, hk, _, _, _, _, _, _, _, _, _ => by omega
  | 1, ℓ, _, _, J, P, hpart, _, _, _, _, _ => by
    rw [show Icc 2 1 = ∅ by decide, prod_empty, mul_one, sum_empty, zero_mul]
    have hpart' := isPartiteComplex_iff.mp hpart
    have hcard : (#(J.simplexCliques P) : ℝ) = ∏ i : Fin ℓ, (#(P i) : ℝ) := by
      rw [card_simplexCliques_eq_sum J hpart'.1,
        sum_congr rfl fun x _ ↦ ite_eq_left fun S hS ↦ by
          rw [hpart'.2.2 le_rfl]; rcases card_eq_one.mp (mem_powersetCard.mp hS).2 with ⟨i, rfl⟩
          exact mem_powersetCard.mpr ⟨by simp [mem_biUnion.mpr ⟨i, mem_univ i, (x i).2⟩], by simp⟩,
        sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_pi, Nat.cast_prod]
      exact prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe]
    rw [hcard, sub_self, abs_zero]
  | k + 2, ℓ, _, hkℓ, J, P, hpart, ε, hε, d, hd, hreg => by
    have hpart' := isPartiteComplex_iff.mp hpart
    have hih := abs_card_simplexCliques_sub_expected_le (k := k + 1) (by omega) (by omega)
      (isPartiteComplex_iff.mpr ⟨hpart'.1, fun j hj ↦ hpart'.2.1 j (hj.trans (Nat.le_succ _)),
        fun _ ↦ hpart'.2.2 (by omega)⟩) hε (fun S hS2 hSk ↦ hd S hS2 (by omega))
      (fun j hj S hS ↦ by
        have hSk : #S ≤ k + 1 := (mem_powersetCard.mp hS).2.le.trans (mem_Icc.mp hj).2
        have hr := isPartitePolyadicRegular_iff.mp (hreg j
          (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩) S hS)
        rwa [isPartitePolyadicRegular_iff,
          show (truncateComplex J).partiteSupportedCliques P S hSk =
            J.partiteSupportedCliques P S (hSk.trans (Nat.le_succ _)) by
            ext M; simp [truncateComplex]])
    have htop := abs_partialSimplexSum_sub_mul_empty_le J hpart'.1 hε
      (fun S hS ↦ hd S (by rw [(mem_powersetCard.mp hS).2]; omega) (mem_powersetCard.mp hS).2.le)
      (fun S hS ↦ hreg (k + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) S hS)
      ((univ : Finset (Fin ℓ)).powersetCard (k + 2)) Subset.rfl
    rw [partialSimplexSum_full hkℓ J hpart'.1, show partialSimplexSum J P ∅ =
        (#((truncateComplex J).simplexCliques P) : ℝ) by
        rw [partialSimplexSum, card_simplexCliques_eq_sum (truncateComplex J) hpart'.1]
        simp [truncateComplex], card_powersetCard, card_univ, Fintype.card_fin] at htop
    set N : ℝ := ∏ i : Fin ℓ, (#(P i) : ℝ)
    set Pk : ℝ := ∏ j ∈ Icc 2 (k + 1), ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S
    set Ptop : ℝ := ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard (k + 2), d S
    have hdt : ∀ S ∈ (univ : Finset (Fin ℓ)).powersetCard (k + 2), 0 ≤ d S ∧ d S ≤ 1 :=
      fun S hS ↦ hd S (by rw [(mem_powersetCard.mp hS).2]; omega) (mem_powersetCard.mp hS).2.le
    have hPtop0 : 0 ≤ Ptop := prod_nonneg fun S hS ↦ (hdt S hS).1
    have hPtop1 : Ptop ≤ 1 := prod_le_one₀ (fun S hS ↦ (hdt S hS).1) fun S hS ↦ (hdt S hS).2
    have hnm : k + 2 ∉ Icc 2 (k + 1) := by simp only [mem_Icc]; omega
    rw [show Icc 2 (k + 2) = insert (k + 2) (Icc 2 (k + 1)) by
        ext j; simp only [mem_Icc, mem_insert]; omega, prod_insert hnm, sum_insert hnm, add_mul]
    have herr0 : 0 ≤ (∑ j ∈ Icc 2 (k + 1),
        (ℓ.choose j : ℝ) * ((2 : ℝ) ^ j * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) * N :=
      mul_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (by positivity) _)) (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have htri : |(#(J.simplexCliques P) : ℝ) - N * (Ptop * Pk)| ≤
        |(#(J.simplexCliques P) : ℝ) - Ptop * (#((truncateComplex J).simplexCliques P) : ℝ)| +
          Ptop * |(#((truncateComplex J).simplexCliques P) : ℝ) - N * Pk| := by
      rw [show (#(J.simplexCliques P) : ℝ) - N * (Ptop * Pk) =
          ((#(J.simplexCliques P) : ℝ) - Ptop * (#((truncateComplex J).simplexCliques P) : ℝ)) +
            Ptop * ((#((truncateComplex J).simplexCliques P) : ℝ) - N * Pk) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hPtop0])
    have hcomb := htri.trans (add_le_add htop (mul_le_mul_of_nonneg_left hih hPtop0))
    nlinarith

/-- **Multiplicative `r = 1` Simplex Counting Corollary**: for all `2 ≤ k ≤ ℓ`, `γ > 0`, and
`d₀ > 0`, there exists `ε₀ ∈ (0, 1]` such that every `ε`-regular `ℓ`-partite `k`-complex with
per-face densities `d S ∈ [d₀, 1]` (and arbitrary part sizes) satisfies
`|#(J.simplexCliques P) - expected| ≤ γ * expected`. -/
theorem exists_eps_simplex_counting.{u} {k ℓ : ℕ} (hk : 2 ≤ k) (hkℓ : k ≤ ℓ)
    {γ d₀ : ℝ} (hγ : 0 < γ) (hd₀ : 0 < d₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {V : Type u} [DecidableEq V] {J : HypergraphComplex k V} {P : Fin ℓ → Finset V},
        J.IsPartiteComplex P →
        ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ {d : Finset (Fin ℓ) → ℝ},
        (∀ S : Finset (Fin ℓ), 2 ≤ #S → #S ≤ k → d₀ ≤ d S ∧ d S ≤ 1) →
        (∀ j (hj : j ∈ Icc 2 k), ∀ S (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard j),
          J.IsPartitePolyadicRegular P S ((mem_powersetCard.mp hS).2.le.trans (mem_Icc.mp hj).2)
            ε (d S) 1) →
        |(#(J.simplexCliques P) : ℝ) -
          (∏ i : Fin ℓ, (#(P i) : ℝ)) *
            (∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S)| ≤
          γ * ((∏ i : Fin ℓ, (#(P i) : ℝ)) *
            (∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S)) := by
  set d₁ : ℝ := min 1 d₀; have hd₁ : 0 < d₁ := lt_min one_pos hd₀
  set D : ℝ := ∏ j ∈ Icc 2 k, d₁ ^ (ℓ.choose j); have hD : 0 < D := prod_pos fun _ _ ↦ pow_pos hd₁ _
  set M : ℝ := ∑ j ∈ Icc 2 k, (ℓ.choose j : ℝ)
  have hM : 0 < M := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_Icc.mpr ⟨le_rfl, hk⟩))
  set η : ℝ := min 1 (γ * D / M); have hη : 0 < η := lt_min one_pos (by positivity)
  refine ⟨min 1 (η ^ (2 ^ k) / (2 : ℝ) ^ k), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro V _ J P hpart ε hε hε_le d hd hreg
  have hterm : ∀ j ∈ Icc 2 k, ((2 : ℝ) ^ j * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ j) ≤ η := fun j hj ↦
    (Real.rpow_le_rpow (by positivity) (((mul_le_mul (pow_le_pow_right₀ (by norm_num)
        (mem_Icc.mp hj).2) (hε_le.trans (min_le_right _ _)) hε (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))).trans <|
      pow_le_pow_of_le_one hη.le (min_le_left _ _)
        (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hj).2)) (by positivity)).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, Nat.cast_pow, Nat.cast_ofNat,
        mul_one_div_cancel (by positivity), Real.rpow_one]
  have hD_le : D ≤ ∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S :=
    prod_le_prod₀ (fun _ _ ↦ pow_nonneg hd₁.le _) fun j hj ↦ by
      rw [show d₁ ^ (ℓ.choose j) = ∏ _S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d₁ by
        rw [prod_const, card_powersetCard, card_univ, Fintype.card_fin]]
      exact prod_le_prod₀ (fun _ _ ↦ hd₁.le) fun S hS ↦ (min_le_right 1 d₀).trans
        (hd S ((mem_powersetCard.mp hS).2 ▸ (mem_Icc.mp hj).1)
          ((mem_powersetCard.mp hS).2 ▸ (mem_Icc.mp hj).2)).1
  have hsum_le : (∑ j ∈ Icc 2 k, (ℓ.choose j : ℝ) * ((2 : ℝ) ^ j * ε) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) ≤
      γ * ∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S :=
    ((sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)).trans_eq
      (sum_mul _ _ _).symm).trans <| ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq
        (mul_div_cancel₀ _ hM.ne')).trans (mul_le_mul_of_nonneg_left hD_le hγ.le)
  exact (abs_card_simplexCliques_sub_expected_le (by omega) hkℓ hpart hε
    (fun S hS2 hSk ↦ ⟨hd₀.le.trans (hd S hS2 hSk).1, (hd S hS2 hSk).2⟩) hreg).trans <|
    (mul_le_mul_of_nonneg_right hsum_le (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans_eq
      (by ring)

/-- **Uniform-level-density `r = 1` Simplex Counting Corollary**: specialization of
`exists_eps_simplex_counting` to level-uniform densities `d S = d_lvl (#S)`. -/
theorem exists_eps_simplex_counting_uniform.{u} {k ℓ : ℕ} (hk : 2 ≤ k) (hkℓ : k ≤ ℓ)
    {γ d₀ : ℝ} (hγ : 0 < γ) (hd₀ : 0 < d₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {V : Type u} [DecidableEq V] {J : HypergraphComplex k V} {P : Fin ℓ → Finset V},
        J.IsPartiteComplex P →
        ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ {d_lvl : ℕ → ℝ},
        (∀ j ∈ Icc 2 k, d₀ ≤ d_lvl j ∧ d_lvl j ≤ 1) →
        (∀ j (hj : j ∈ Icc 2 k), ∀ S (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard j),
          J.IsPartitePolyadicRegular P S ((mem_powersetCard.mp hS).2.le.trans (mem_Icc.mp hj).2)
            ε (d_lvl j) 1) →
        |(#(J.simplexCliques P) : ℝ) -
          (∏ i : Fin ℓ, (#(P i) : ℝ)) * (∏ j ∈ Icc 2 k, (d_lvl j) ^ (ℓ.choose j))| ≤
          γ * ((∏ i : Fin ℓ, (#(P i) : ℝ)) * (∏ j ∈ Icc 2 k, (d_lvl j) ^ (ℓ.choose j))) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le1, hmain⟩ := exists_eps_simplex_counting.{u} hk hkℓ hγ hd₀
  refine ⟨ε₀, hε₀_pos, hε₀_le1, ?_⟩
  intro V _ J P hpart ε hε hε_le d_lvl hd hreg
  have hprod : (∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d_lvl #S) =
      ∏ j ∈ Icc 2 k, (d_lvl j) ^ (ℓ.choose j) := prod_congr rfl fun j _ ↦ by
    rw [prod_congr rfl fun S hS ↦ congrArg d_lvl (mem_powersetCard.mp hS).2,
      prod_const, card_powersetCard, card_univ, Fintype.card_fin]
  simpa only [hprod] using hmain hpart hε hε_le (d := fun S ↦ d_lvl #S)
    (fun S hS2 hSk ↦ hd #S (mem_Icc.mpr ⟨hS2, hSk⟩))
    fun j hj S hS ↦ (mem_powersetCard.mp hS).2.symm ▸ hreg j hj S hS

/-- **Varying Top-Level Density `r = 1` Simplex Counting Corollary**: allows any top-level `k`-tuple
`S` to either have density `d S ∈ [d₀, 1]` or have `d S = 0` with no top-level faces supported on
`S`. -/
theorem exists_eps_simplex_counting_top_varying.{u} {k ℓ : ℕ} (hk : 2 ≤ k) (hkℓ : k ≤ ℓ)
    {γ d₀ : ℝ} (hγ : 0 < γ) (hd₀ : 0 < d₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {V : Type u} [DecidableEq V] {J : HypergraphComplex k V} {P : Fin ℓ → Finset V},
        J.IsPartiteComplex P →
        ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ {d : Finset (Fin ℓ) → ℝ},
        (∀ S : Finset (Fin ℓ), 2 ≤ #S → #S < k → d₀ ≤ d S ∧ d S ≤ 1) →
        (∀ S (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard k),
          (d S = 0 ∧ Disjoint (J.faces k le_rfl)
            (J.partiteSupportedCliques P S (mem_powersetCard.mp hS).2.le)) ∨
          (d₀ ≤ d S ∧ d S ≤ 1)) →
        (∀ j (hj : j ∈ Icc 2 k), ∀ S (hS : S ∈ (univ : Finset (Fin ℓ)).powersetCard j),
          J.IsPartitePolyadicRegular P S ((mem_powersetCard.mp hS).2.le.trans (mem_Icc.mp hj).2)
            ε (d S) 1) →
        |(#(J.simplexCliques P) : ℝ) -
          (∏ i : Fin ℓ, (#(P i) : ℝ)) *
            (∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S)| ≤
          γ * ((∏ i : Fin ℓ, (#(P i) : ℝ)) *
            (∏ j ∈ Icc 2 k, ∏ S ∈ (univ : Finset (Fin ℓ)).powersetCard j, d S)) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le1, hmain⟩ := exists_eps_simplex_counting.{u} hk hkℓ hγ hd₀
  refine ⟨ε₀, hε₀_pos, hε₀_le1, ?_⟩
  intro V _ J P hpart ε hε hε_le d hd_low hd_top hreg
  by_cases hzero : ∃ S₀, ∃ hS₀ : S₀ ∈ (univ : Finset (Fin ℓ)).powersetCard k,
      d S₀ = 0 ∧ Disjoint (J.faces k le_rfl)
        (J.partiteSupportedCliques P S₀ (mem_powersetCard.mp hS₀).2.le)
  · rcases hzero with ⟨S₀, hS₀, hd0, hdisj_top⟩
    have hemp : J.simplexCliques P = ∅ := eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
      rcases mem_simplexCliques.mp hM with ⟨hMp, hcross, hsub⟩
      obtain ⟨x, rfl⟩ := tupleImage_surj hMp hcross
      have htr := tupleImage_transversal (isPartiteComplex_iff.mp hpart).1 x S₀
      have hM₀ := hsub (mem_powersetCard.mpr ⟨image_subset_image (subset_univ S₀),
        by rw [(mem_powersetCard.mp htr.1).2, (mem_powersetCard.mp hS₀).2]⟩)
      exact Finset.disjoint_left.mp hdisj_top hM₀ (mem_partiteSupportedCliques.mpr
        ⟨htr.1, htr.2, fun g hg ↦ by
          have hdown := J.down_closed k le_rfl _ hM₀ g (mem_powersetCard.mp hg).1
            (by rw [(mem_powersetCard.mp hg).2, (mem_powersetCard.mp hS₀).2]; omega)
          rwa [PolyadicCounting.faces_eq_of_eq J (mem_powersetCard.mp hg).2] at hdown⟩)
    rw [hemp, card_empty, Nat.cast_zero,
      prod_eq_zero (mem_Icc.mpr ⟨hk, le_rfl⟩) (prod_eq_zero hS₀ hd0),
      mul_zero, sub_self, abs_zero, mul_zero]
  · refine hmain hpart hε hε_le (fun S hS2 hSk ↦ (lt_or_eq_of_le hSk).elim (hd_low S hS2)
      fun heq ↦ (hd_top S (mem_powersetCard.mpr ⟨subset_univ S, heq⟩)).elim
        (fun h0 ↦ (hzero ⟨S, mem_powersetCard.mpr ⟨subset_univ S, heq⟩, h0⟩).elim) id) hreg

end SimplexCounting

end HypergraphComplex

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness for `centeredPartiteTensor` on `Fin 4` split into `{0, 1}` and `{2, 3}`. -/
theorem centeredPartiteTensor_complete_fin4_eq_zero :
    let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    let H : Finset (Finset (Fin 4)) := {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
    let G : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 1
    (∀ x, centeredPartiteTensor P H G 1 x = 0) ∧ rawBoxSum (centeredPartiteTensor P H G 1) = 0 := by
  intro P H G
  have hzero : ∀ x, centeredPartiteTensor P H G 1 x = 0 := fun x ↦ by
    have hx0 : (x 0).1 = 0 ∨ (x 0).1 = 1 := by
      simpa only [P, ↓reduceIte, mem_insert, mem_singleton] using (x 0).2
    have hx1 : (x 1).1 = 2 ∨ (x 1).1 = 3 := by
      simpa only [P, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mem_insert, mem_singleton] using
        (x 1).2
    rw [centeredPartiteTensor_apply, show (univ.image fun i : Fin 2 ↦ (x i).1) = {(x 0).1, (x 1).1}
      by ext v; simp [Fin.exists_fin_two, eq_comm]]
    have hH : {(x 0).1, (x 1).1} ∈ H := by
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> simp [H, h0, h1]
    simp [hH]
  exact ⟨hzero, by rw [show centeredPartiteTensor P H G 1 = fun _ ↦ 0 from funext hzero,
    rawBoxSum_zero]⟩

/-- Negative witness for `centeredPartiteTensor` on `Fin 4` split into `{0, 1}` and `{2, 3}`. -/
theorem centeredPartiteTensor_empty_fin4_ne_zero :
    let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    let G : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 1
    (∃ x, centeredPartiteTensor P ∅ G 1 x ≠ 0) ∧
      0 < rawBoxSum (centeredPartiteTensor P ∅ G 1) := by
  intro P G
  have hdisj : Pairwise fun i i' : Fin 2 ↦ Disjoint (P i) (P i') := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [P]
  have hval : ∀ x, centeredPartiteTensor P ∅ G 1 x = -1 := fun x ↦ by
    have htr := (tupleImage_transversal hdisj x univ).1
    simp only [card_univ, Fintype.card_fin] at htr
    have hmem : (univ.image fun i : Fin 2 ↦ (x i).1) ∈ supportedCliques (univ.biUnion P) 1 2 G :=
      mem_supportedCliques.mpr ⟨htr, fun _ hf ↦
        mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hf).2⟩⟩
    simp [centeredPartiteTensor_apply, hmem]
  have hgcs := abs_sum_mul_prod_pow_le_rawBoxSum (centeredPartiteTensor P ∅ G 1) (fun _ _ ↦ 1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ by norm_num)
  simp only [hval, prod_const_one, mul_one, sum_const, card_univ, nsmul_eq_mul, Fintype.card_pi,
    Nat.cast_prod, Fintype.card_coe] at hgcs
  rw [Fin.prod_univ_two] at hgcs; norm_num [P] at hgcs
  exact ⟨⟨fun i ↦ if h : i = 0 then ⟨0, by simp [P, h]⟩ else ⟨2, by simp [P, h]⟩,
    by rw [hval]; norm_num⟩, by linarith⟩

/-- Positive witness for `HypergraphComplex.simplexCliques` on `Fin 6`: `completePartite 2 P` has
`8` transversal triangles. -/
theorem card_simplexCliques_completePartite_fin6 :
    let P : Fin 3 → Finset (Fin 6) :=
      fun i ↦ if i = 0 then {0, 1} else if i = 1 then {2, 3} else {4, 5}
    (HypergraphComplex.completePartite 2 P).IsPartiteComplex P ∧
      #((HypergraphComplex.completePartite 2 P).simplexCliques P) = 8 := by
  intro P
  have hdisj : Pairwise fun i i' : Fin 3 ↦ Disjoint (P i) (P i') := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [P]
  refine ⟨HypergraphComplex.isPartiteComplex_completePartite 2 hdisj, ?_⟩
  have hsum := HypergraphComplex.card_simplexCliques_eq_sum (HypergraphComplex.completePartite 2 P)
    hdisj
  have h1 : ∀ (x : ∀ i : Fin 3, {v : Fin 6 // v ∈ P i}),
      ∀ S ∈ (univ : Finset (Fin 3)).powersetCard 2,
        (S.image fun i ↦ (x i).1) ∈ (HypergraphComplex.completePartite 2 P).faces 2 le_rfl :=
    fun x S hS ↦ (HypergraphComplex.mem_faces_completePartite 2 P 2 le_rfl).mpr
      ⟨mem_powersetCard.mpr ⟨(mem_powersetCard.mp (tupleImage_transversal hdisj x S).1).1.trans
          (biUnion_subset_biUnion_of_subset_left P (subset_univ S)),
        by rw [(mem_powersetCard.mp (tupleImage_transversal hdisj x S).1).2,
          (mem_powersetCard.mp hS).2]⟩,
        fun i ↦ (card_le_card (inter_subset_inter_right (image_subset_image (subset_univ S)))).trans
          ((tupleImage_transversal hdisj x univ).2 i (mem_univ i)).le⟩
  rw [sum_congr rfl fun x _ ↦ ite_eq_left (h1 x), sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_pi, Fin.prod_univ_three, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe] at hsum
  norm_num [P] at hsum; exact_mod_cast hsum

/-- Negative witness for `HypergraphComplex.simplexCliques` on `Fin 6`: a `3`-partite `2`-complex
with empty level-`2` faces has no transversal triangles. -/
theorem simplexCliques_empty_top_fin6 :
    let P : Fin 3 → Finset (Fin 6) :=
      fun i ↦ if i = 0 then {0, 1} else if i = 1 then {2, 3} else {4, 5}
    let J : HypergraphComplex 2 (Fin 6) :=
      { faces := fun j _ ↦ if j = 0 then {∅} else if j = 1 then univ.powersetCard 1 else ∅
        face_card := fun j _ s hs ↦ by
          split_ifs at hs with h0 h1
          · rw [mem_singleton.mp hs, h0, card_empty]
          · rw [(mem_powersetCard.mp hs).2, h1]
          · exact (notMem_empty s hs).elim
        down_closed := fun j _ s hs t hts _ ↦ by
          split_ifs at hs with h0 h1
          · simp [subset_empty.mp (mem_singleton.mp hs ▸ hts)]
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
              ((card_le_card hts).trans (mem_powersetCard.mp hs).2.le) with hc0 | hc1
            · simp [card_eq_zero.mp hc0]
            · simp [hc1, mem_powersetCard]
          · exact (notMem_empty s hs).elim
        empty_mem := by simp }
    J.IsPartiteComplex P ∧ J.simplexCliques P = ∅ := by
  intro P J
  have hU : univ.biUnion P = (univ : Finset (Fin 6)) := by decide
  refine ⟨HypergraphComplex.isPartiteComplex_iff.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [P], fun j hj f hf ↦ by
      refine ⟨hU ▸ subset_univ f, fun i ↦ (card_le_card inter_subset_left).trans ?_⟩
      dsimp only [J] at hf; split_ifs at hf with h0 h1
      · rw [mem_singleton.mp hf, card_empty]; omega
      · rw [(mem_powersetCard.mp hf).2]
      · exact (notMem_empty f hf).elim, fun _ ↦ by simp [J, hU]⟩,
    eq_empty_iff_forall_notMem.mpr fun M hM ↦ ?_⟩
  rcases HypergraphComplex.mem_simplexCliques.mp hM with ⟨hMp, -, hsub⟩
  obtain ⟨g, hg⟩ := card_pos.mp (by rw [card_powersetCard, (mem_powersetCard.mp hMp).2]; decide :
    0 < #(M.powersetCard 2))
  exact notMem_empty g (hsub hg)

end Witnesses

end TauCeti
