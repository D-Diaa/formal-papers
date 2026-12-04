module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Hall.Basic

/-!
# Combinatorial Disjointification, Degree-2 Kahane, and Diagonal $\ell^1$-Envelope Machinery

This module supplies the (under standard Lean axioms) combinatorial, probabilistic, and quasi-normed
basis tools
shared by the intrinsic polydisc Hardy UTAP proof (`PolydiscHardyUtap`) and the
Albiac–Ansorena–Wojtaszczyk direct-sum splitting proof (`PolydiscHardySplitting`):

1. **Infinite $M$-to-$1$ Hall's Marriage** (`exists_injective_prod_of_card_le_mul_biUnion`).
2. **Cantor–Bernstein for quasi-unconditional bases**
   (`exists_equiv_isQuasiEquivalentSeq_of_embeddings`).
3. **Pigeonhole + Hall's Marriage Disjointification Theorem**
   (`exists_injective_isQuasiEquivalentSeq_of_multivalued`): turns an $M$-to-$1$ embedding of a
   self-reproducing basis `(u)` into `(v)` into a genuine $1$-to-$1$ embedding `u ~ v ∘ Φ`.
4. **Degree-1 and Degree-2 Kahane inequalities** in `ℂ` (with explicit sharp constant `27` for
   $L^4/L^2$, yielding `27 ^ ((2 - p) / 2)` for $0 < p < 2$) and pointwise lifting to
   `PolydiscHardy p d`.
5. **Diagonal $\ell^1$-envelope domination** (`exists_sum_norm_le_of_diagonal_l1_factor`):
   any subbasis `(z_n)_{n ∈ A}` factoring diagonally through an `ℓ^1`-dominated basis `(e_k)`
   is itself `ℓ^1`-dominated.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace PolydiscHardyCombinatorics

/-! ### Section 1: Infinite $M$-to-$1$ Hall's Marriage and Cantor–Bernstein -/

section Combinatorics

/-- Infinite $M$-to-$1$ Hall's Marriage Theorem: if every finite `s : Finset ι` satisfies
`#s ≤ M * #(s.biUnion t)`, then there exists an injective map `f : ι → α × Fin M` with
`(f x).1 ∈ t x` for every `x : ι`. -/
theorem exists_injective_prod_of_card_le_mul_biUnion {ι α : Type*} [DecidableEq α]
    (M : ℕ) (t : ι → Finset α) (h : ∀ s : Finset ι, #s ≤ M * #(s.biUnion t)) :
    ∃ f : ι → α × Fin M, Injective f ∧ ∀ x : ι, (f x).1 ∈ t x := by
  let t' : ι → Finset (α × Fin M) := fun x ↦ t x ×ˢ (Finset.univ : Finset (Fin M))
  have hHall : ∀ s : Finset ι, #s ≤ #(s.biUnion t') := fun s ↦ by
    have hEq : s.biUnion t' = s.biUnion t ×ˢ (Finset.univ : Finset (Fin M)) := by
      ext ⟨a, j⟩
      simp [t', Finset.mem_biUnion, Finset.mem_product]
    rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact h s
  obtain ⟨f, hf_inj, hf_mem⟩ := Finset.all_card_le_biUnion_card_iff_exists_injective t' |>.mp hHall
  exact ⟨f, hf_inj, fun x ↦ (Finset.mem_product.mp (hf_mem x)).1⟩

/-- Explicit Cantor–Bernstein partition for two injections `φ ψ : ℕ → ℕ`: produces a bijection
`e : ℕ ≃ ℕ` and a set `S : Set ℕ` such that `e n = φ n` on `S` and `ψ (e n) = n` on `Sᶜ`. -/
theorem exists_equiv_partition_of_injective {φ ψ : ℕ → ℕ} (hφ : Injective φ) (hψ : Injective ψ) :
    ∃ (e : ℕ ≃ ℕ) (S : Set ℕ), (∀ n ∈ S, e n = φ n) ∧ (∀ n ∉ S, ψ (e n) = n) := by
  classical
  let A₀ : Set ℕ := (Set.range ψ)ᶜ
  let S : Set ℕ := ⋃ k : ℕ, ((ψ ∘ φ)^[k]) '' A₀
  have hS_not_mem : ∀ n ∉ S, n ∈ Set.range ψ := fun n hn ↦ by
    by_contra hnot
    exact hn (Set.mem_iUnion.mpr ⟨0, n, hnot, rfl⟩)
  have hmem_S_of_image : ∀ n ∈ S, ψ (φ n) ∈ S := fun n hn ↦ by
    obtain ⟨k, m, hm, rfl⟩ := Set.mem_iUnion.mp hn
    refine Set.mem_iUnion.mpr ⟨k + 1, m, hm, ?_⟩
    rw [Function.iterate_succ_apply']
    rfl
  have hmem_S_iff : ∀ y : ℕ, ψ y ∈ S ↔ ∃ n ∈ S, y = φ n := fun y ↦ by
    constructor
    · intro hy
      obtain ⟨k, m, hm, hEq⟩ := Set.mem_iUnion.mp hy
      cases k with
      | zero => exact (hm ⟨y, hEq.symm⟩).elim
      | succ k =>
        rw [Function.iterate_succ_apply'] at hEq
        exact ⟨(ψ ∘ φ)^[k] m, Set.mem_iUnion.mpr ⟨k, m, hm, rfl⟩, (hψ hEq).symm⟩
    · rintro ⟨n, hn, rfl⟩
      exact hmem_S_of_image n hn
  let toFun : ℕ → ℕ := fun n ↦
    if h : n ∈ S then φ n else Classical.choose (hS_not_mem n h)
  have hto_S : ∀ n ∈ S, toFun n = φ n := fun n hn ↦ dite_eq_left hn
  have hto_Sc : ∀ n ∉ S, ψ (toFun n) = n := fun n hn ↦ by
    simp only [toFun, dite_eq_right hn]
    exact Classical.choose_spec (hS_not_mem n hn)
  have hinj : Injective toFun := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [hto_S a ha, hto_S b hb] at hab; exact hφ hab
    · rw [hto_S a ha] at hab
      have hψb : ψ (φ a) = b := by rw [hab]; exact hto_Sc b hb
      exact (hb (hψb ▸ hmem_S_of_image a ha)).elim
    · rw [hto_S b hb] at hab
      have hψa : ψ (φ b) = a := by rw [← hab]; exact hto_Sc a ha
      exact (ha (hψa ▸ hmem_S_of_image b hb)).elim
    · rw [← hto_Sc a ha, ← hto_Sc b hb, hab]
  have hsurj : Surjective toFun := by
    intro y
    by_cases hy : ψ y ∈ S
    · obtain ⟨n, hn, rfl⟩ := (hmem_S_iff y).mp hy
      exact ⟨n, hto_S n hn⟩
    · refine ⟨ψ y, ?_⟩
      exact hψ (hto_Sc (ψ y) hy)
  exact ⟨Equiv.ofBijective toFun ⟨hinj, hsurj⟩, S,
    fun n hn ↦ hto_S n hn, fun n hn ↦ hto_Sc n hn⟩

/-- **Cantor–Bernstein for quasi-unconditional bases**: if `(u, eu)` and `(v, ev)` are
quasi-unconditional bases in quasi-normed spaces and each embeds equivalently as a subsequence
of the other, then `u` and `v` are permutatively equivalent. -/
theorem exists_equiv_isQuasiEquivalentSeq_of_embeddings {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    [AddCommGroup Y] [Module 𝕜 Y] [Norm Y] [UniformSpace Y] [Bornology Y]
    {KX KY : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    (hY : NormedSpace.IsQuasiNormedSpace 𝕜 Y KY)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    {v : ℕ → Y} {ev : ℕ → (Y →L[𝕜] 𝕜)} (hv : NormedSpace.IsQuasiUnconditionalBasis v ev)
    {φ ψ : ℕ → ℕ} (hφ : Injective φ) (hψ : Injective ψ)
    (huv : NormedSpace.IsQuasiEquivalentSeq 𝕜 u (v ∘ φ))
    (hvu : NormedSpace.IsQuasiEquivalentSeq 𝕜 v (u ∘ ψ)) :
    ∃ p : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 u (v ∘ p) := by
  classical
  obtain ⟨p, S, hpS, hpSc⟩ := exists_equiv_partition_of_injective hφ hψ
  obtain ⟨_, _, Ku, hKu1, hKu⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨_, _, Kv, hKv1, hKv⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff v ev).mp hv
  obtain ⟨huv1, huv2⟩ := (NormedSpace.isQuasiEquivalentSeq_iff).mp huv
  obtain ⟨hvu1, hvu2⟩ := (NormedSpace.isQuasiEquivalentSeq_iff).mp hvu
  obtain ⟨C₁, hC₁0, hC₁⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp huv1
  obtain ⟨C₂, hC₂0, hC₂⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp huv2
  obtain ⟨D₁, hD₁0, hD₁⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hvu1
  obtain ⟨D₂, hD₂0, hD₂⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hvu2
  have hKu_pos : 0 < Ku := zero_lt_one.trans_le hKu1
  have hKv_pos : 0 < Kv := zero_lt_one.trans_le hKv1
  have hKX_pos : 0 < KX := zero_lt_one.trans_le hX.one_le
  have hKY_pos : 0 < KY := zero_lt_one.trans_le hY.one_le
  have hKX0 : 0 ≤ KX := hKX_pos.le
  have hKY0 : 0 ≤ KY := hKY_pos.le
  refine ⟨p, (NormedSpace.isQuasiEquivalentSeq_iff).mpr
    ⟨(NormedSpace.isQuasiDominatedBy_iff).mpr
        ⟨KX * (C₁ * Kv + D₂ * Kv), by positivity, fun σ a ↦ ?_⟩,
     (NormedSpace.isQuasiDominatedBy_iff).mpr
        ⟨KY * (C₂ * Ku + D₁ * Ku), by positivity, fun σ a ↦ ?_⟩⟩⟩
  · let σ₁ := σ.filter (fun n ↦ n ∈ S)
    let σ₂ := σ.filter (fun n ↦ n ∉ S)
    have hsplit_u : (∑ n ∈ σ, a n • u n) = (∑ n ∈ σ₁, a n • u n) + ∑ n ∈ σ₂, a n • u n :=
      (Finset.sum_filter_add_sum_filter_not σ (fun n ↦ n ∈ S) _).symm
    let y : Y := ∑ n ∈ σ, a n • v (p n)
    have hv_proj : ∀ τ : Finset ℕ, τ ⊆ σ → ‖∑ n ∈ τ, a n • v (p n)‖ ≤ Kv * ‖y‖ := by
      intro τ hτ
      have hrew : (∑ n ∈ τ, a n • v (p n)) =
          ∑ m ∈ τ.image p, ((1 : 𝕜) * ev m y) • v m := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ p.injective h)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hev : ev (p n) y = a n := by
          have hy_rew : y = ∑ m ∈ σ.image p, a (p.symm m) • v m := by
            dsimp [y]
            rw [Finset.sum_image (fun _ _ _ _ h ↦ p.injective h)]
            exact Finset.sum_congr rfl fun i _ ↦ by simp
          rw [hy_rew, hv.eval_sum, ite_eq_left (Finset.mem_image_of_mem p (hτ hn))]
          simp
        rw [hev, one_mul]
      rw [hrew]
      exact hKv y (τ.image p) (fun _ ↦ 1) (fun _ _ ↦ by simp)
    have hpart1 : ‖∑ n ∈ σ₁, a n • u n‖ ≤ C₁ * Kv * ‖y‖ := by
      have hφ_eq : (∑ n ∈ σ₁, a n • (v ∘ φ) n) = ∑ n ∈ σ₁, a n • v (p n) :=
        Finset.sum_congr rfl fun n hn ↦ by
          simp only [Function.comp_apply, hpS n (Finset.mem_filter.mp hn).2]
      calc
        ‖∑ n ∈ σ₁, a n • u n‖ ≤ C₁ * ‖∑ n ∈ σ₁, a n • (v ∘ φ) n‖ := hC₁ σ₁ a
        _ = C₁ * ‖∑ n ∈ σ₁, a n • v (p n)‖ := by rw [hφ_eq]
        _ ≤ C₁ * (Kv * ‖y‖) := mul_le_mul_of_nonneg_left
            (hv_proj σ₁ (Finset.filter_subset _ _)) hC₁0.le
        _ = C₁ * Kv * ‖y‖ := by ring
    have hpart2 : ‖∑ n ∈ σ₂, a n • u n‖ ≤ D₂ * Kv * ‖y‖ := by
      let b : ℕ → 𝕜 := fun m ↦ a (p.symm m)
      have hu_rew : (∑ n ∈ σ₂, a n • u n) = ∑ m ∈ σ₂.image p, b m • (u ∘ ψ) m := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ p.injective h)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp only [b, Function.comp_apply, Equiv.symm_apply_apply,
          hpSc n (Finset.mem_filter.mp hn).2]
      have hv_rew : (∑ m ∈ σ₂.image p, b m • v m) = ∑ n ∈ σ₂, a n • v (p n) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ p.injective h)]
        refine Finset.sum_congr rfl fun n _ ↦ by simp [b]
      calc
        ‖∑ n ∈ σ₂, a n • u n‖ = ‖∑ m ∈ σ₂.image p, b m • (u ∘ ψ) m‖ := by rw [hu_rew]
        _ ≤ D₂ * ‖∑ m ∈ σ₂.image p, b m • v m‖ := hD₂ (σ₂.image p) b
        _ = D₂ * ‖∑ n ∈ σ₂, a n • v (p n)‖ := by rw [hv_rew]
        _ ≤ D₂ * (Kv * ‖y‖) := mul_le_mul_of_nonneg_left
            (hv_proj σ₂ (Finset.filter_subset _ _)) hD₂0.le
        _ = D₂ * Kv * ‖y‖ := by ring
    rw [hsplit_u]
    calc
      ‖(∑ n ∈ σ₁, a n • u n) + ∑ n ∈ σ₂, a n • u n‖
          ≤ KX * (‖∑ n ∈ σ₁, a n • u n‖ + ‖∑ n ∈ σ₂, a n • u n‖) := hX.norm_add_le _ _
      _ ≤ KX * (C₁ * Kv * ‖y‖ + D₂ * Kv * ‖y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hKX0
      _ = KX * (C₁ * Kv + D₂ * Kv) * ‖y‖ := by ring
  · let σ₁ := σ.filter (fun n ↦ n ∈ S)
    let σ₂ := σ.filter (fun n ↦ n ∉ S)
    have hsplit_v : (∑ n ∈ σ, a n • v (p n)) =
        (∑ n ∈ σ₁, a n • v (p n)) + ∑ n ∈ σ₂, a n • v (p n) :=
      (Finset.sum_filter_add_sum_filter_not σ (fun n ↦ n ∈ S) _).symm
    let x : X := ∑ n ∈ σ, a n • u n
    have hu_proj : ∀ τ : Finset ℕ, τ ⊆ σ → ‖∑ n ∈ τ, a n • u n‖ ≤ Ku * ‖x‖ := by
      intro τ hτ
      have hrew : (∑ n ∈ τ, a n • u n) = ∑ n ∈ τ, ((1 : 𝕜) * eu n x) • u n :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [hu.eval_sum, ite_eq_left (hτ hn), one_mul]
      rw [hrew]
      exact hKu x τ (fun _ ↦ 1) (fun _ _ ↦ by simp)
    have hpart1 : ‖∑ n ∈ σ₁, a n • v (p n)‖ ≤ C₂ * Ku * ‖x‖ := by
      have hφ_eq : (∑ n ∈ σ₁, a n • v (p n)) = ∑ n ∈ σ₁, a n • (v ∘ φ) n :=
        Finset.sum_congr rfl fun n hn ↦ by
          simp only [Function.comp_apply, hpS n (Finset.mem_filter.mp hn).2]
      calc
        ‖∑ n ∈ σ₁, a n • v (p n)‖ = ‖∑ n ∈ σ₁, a n • (v ∘ φ) n‖ := by rw [hφ_eq]
        _ ≤ C₂ * ‖∑ n ∈ σ₁, a n • u n‖ := hC₂ σ₁ a
        _ ≤ C₂ * (Ku * ‖x‖) := mul_le_mul_of_nonneg_left
            (hu_proj σ₁ (Finset.filter_subset _ _)) hC₂0.le
        _ = C₂ * Ku * ‖x‖ := by ring
    have hpart2 : ‖∑ n ∈ σ₂, a n • v (p n)‖ ≤ D₁ * Ku * ‖x‖ := by
      let b : ℕ → 𝕜 := fun m ↦ a (p.symm m)
      have hv_rew : (∑ n ∈ σ₂, a n • v (p n)) = ∑ m ∈ σ₂.image p, b m • v m := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ p.injective h)]
        refine Finset.sum_congr rfl fun n _ ↦ by simp [b]
      have hu_rew : (∑ m ∈ σ₂.image p, b m • (u ∘ ψ) m) = ∑ n ∈ σ₂, a n • u n := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ p.injective h)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp only [b, Function.comp_apply, Equiv.symm_apply_apply,
          hpSc n (Finset.mem_filter.mp hn).2]
      calc
        ‖∑ n ∈ σ₂, a n • v (p n)‖ = ‖∑ m ∈ σ₂.image p, b m • v m‖ := by rw [hv_rew]
        _ ≤ D₁ * ‖∑ m ∈ σ₂.image p, b m • (u ∘ ψ) m‖ := hD₁ (σ₂.image p) b
        _ = D₁ * ‖∑ n ∈ σ₂, a n • u n‖ := by rw [hu_rew]
        _ ≤ D₁ * (Ku * ‖x‖) := mul_le_mul_of_nonneg_left
            (hu_proj σ₂ (Finset.filter_subset _ _)) hD₁0.le
        _ = D₁ * Ku * ‖x‖ := by ring
    change ‖∑ n ∈ σ, a n • v (p n)‖ ≤ _
    rw [hsplit_v]
    calc
      ‖(∑ n ∈ σ₁, a n • v (p n)) + ∑ n ∈ σ₂, a n • v (p n)‖
          ≤ KY * (‖∑ n ∈ σ₁, a n • v (p n)‖ + ‖∑ n ∈ σ₂, a n • v (p n)‖) := hY.norm_add_le _ _
      _ ≤ KY * (C₂ * Ku * ‖x‖ + D₁ * Ku * ‖x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hKY0
      _ = KY * (C₂ * Ku + D₁ * Ku) * ‖x‖ := by ring

/-- Helper: quasi-triangle bound for a finite sum over a `Fintype`. -/
theorem norm_sum_le_pow_mul_sum {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {ι : Type*} (s : Finset ι) (f : ι → X) :
    ‖∑ i ∈ s, f i‖ ≤ K ^ #s * ∑ i ∈ s, ‖f i‖ := by
  classical
  have hK1 : 1 ≤ K := hX.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  induction s using Finset.induction_on with
  | empty => simp [hX.norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hKpow : 1 ≤ K ^ #s := one_le_pow₀ hK1
    calc
      ‖f a + ∑ i ∈ s, f i‖ ≤ K * (‖f a‖ + ‖∑ i ∈ s, f i‖) := hX.norm_add_le _ _
      _ ≤ K * (K ^ #s * ‖f a‖ + K ^ #s * ∑ i ∈ s, ‖f i‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ih) hK0
          exact le_mul_of_one_le_left (hX.norm_nonneg _) hKpow
      _ = K ^ #s * K * (‖f a‖ + ∑ i ∈ s, ‖f i‖) := by ring

/-- **Pigeonhole + Infinite Hall's Marriage Disjointification Theorem**:
if `(u, eu)` admits `R = M * (M - 1) + 1` pairwise disjoint self-reproducing copies inside itself,
and `(u)` embeds `M`-to-`1` equivalently into `(v, ev)`, then `(u)` embeds `1`-to-`1` equivalently
into `(v)`. -/
theorem exists_injective_isQuasiEquivalentSeq_of_multivalued {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    [AddCommGroup Y] [Module 𝕜 Y] [Norm Y] [UniformSpace Y] [Bornology Y]
    {KX KY : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    (hY : NormedSpace.IsQuasiNormedSpace 𝕜 Y KY)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    {v : ℕ → Y} {ev : ℕ → (Y →L[𝕜] 𝕜)} (hv : NormedSpace.IsQuasiUnconditionalBasis v ev)
    {M : ℕ} (hM : 1 ≤ M)
    {σ : Fin (M * (M - 1) + 1) × ℕ → ℕ} (hσ_inj : Injective σ)
    (hσ_eq : ∀ r : Fin (M * (M - 1) + 1),
      NormedSpace.IsQuasiEquivalentSeq 𝕜 (fun n ↦ u (σ (r, n))) u)
    {φ : ℕ → ℕ} {χ : ℕ → Fin M} (hφχ_inj : Injective (fun n ↦ (φ n, χ n)))
    {C₁ C₂ : ℝ} (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂)
    (hcol_eq : ∀ (j : Fin M) (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, χ n = j) →
      ‖∑ n ∈ F, a n • u n‖ ≤ C₁ * ‖∑ n ∈ F, a n • v (φ n)‖ ∧
      ‖∑ n ∈ F, a n • v (φ n)‖ ≤ C₂ * ‖∑ n ∈ F, a n • u n‖) :
    ∃ Φ : ℕ → ℕ, Injective Φ ∧ NormedSpace.IsQuasiEquivalentSeq 𝕜 u (v ∘ Φ) := by
  classical
  let R : ℕ := M * (M - 1) + 1
  have hchoose_col : ∀ n : ℕ, ∃ (c : Fin M) (A : Finset (Fin R)),
      #A = M ∧ ∀ r ∈ A, χ (σ (r, n)) = c := fun n ↦ by
    have hex : ∃ c : Fin M, M ≤ #(Finset.univ.filter fun r : Fin R ↦ χ (σ (r, n)) = c) := by
      by_contra hnot
      push Not at hnot
      have hle : ∀ c : Fin M, #(Finset.univ.filter fun r : Fin R ↦ χ (σ (r, n)) = c) ≤ M - 1 :=
        fun c ↦ by have := hnot c; omega
      have hcard_eq : #(Finset.univ : Finset (Fin R)) =
          ∑ c : Fin M, #(Finset.univ.filter fun r : Fin R ↦ χ (σ (r, n)) = c) :=
        Finset.card_eq_sum_card_fiberwise (f := fun r : Fin R ↦ χ (σ (r, n)))
          (fun _ _ ↦ Finset.mem_univ _)
      have hsum_le : ∑ c : Fin M, #(Finset.univ.filter fun r : Fin R ↦ χ (σ (r, n)) = c) ≤
          M * (M - 1) := by
        calc
          ∑ c : Fin M, #(Finset.univ.filter fun r : Fin R ↦ χ (σ (r, n)) = c)
              ≤ ∑ _c : Fin M, (M - 1) := Finset.sum_le_sum fun c _ ↦ hle c
          _ = M * (M - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hR_le : R ≤ M * (M - 1) := by
        simpa only [Finset.card_univ, Fintype.card_fin] using hcard_eq.le.trans hsum_le
      omega
    obtain ⟨c, hle⟩ := hex
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨c, A, hAcard, fun r hr ↦ (Finset.mem_filter.mp (hAsub hr)).2⟩
  choose c A hAcard hAcol using hchoose_col
  let t : ℕ → Finset ℕ := fun n ↦ (A n).image (fun r ↦ φ (σ (r, n)))
  have ht_card : ∀ n : ℕ, #(t n) = M := fun n ↦ by
    rw [Finset.card_image_of_injOn]
    · exact hAcard n
    · intro r₁ hr₁ r₂ hr₂ hEq
      have hcol_eq' : χ (σ (r₁, n)) = χ (σ (r₂, n)) := by
        rw [hAcol n r₁ hr₁, hAcol n r₂ hr₂]
      have hσEq : σ (r₁, n) = σ (r₂, n) := hφχ_inj (Prod.ext hEq hcol_eq')
      exact congrArg Prod.fst (hσ_inj hσEq)
  have hHall : ∀ s : Finset ℕ, #s ≤ #(s.biUnion t) := fun s ↦ by
    have hdeg : ∀ k ∈ s.biUnion t, #(s.filter fun n ↦ k ∈ t n) ≤ M := fun k _ ↦ by
      have hinj_c : Set.InjOn c (s.filter fun n ↦ k ∈ t n : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hc_eq
        have h1 : k ∈ t n₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
        have h2 : k ∈ t n₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
        obtain ⟨r₁, hr₁, hφ₁⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr₂, hφ₂⟩ := Finset.mem_image.mp h2
        have hpair : (φ (σ (r₁, n₁)), χ (σ (r₁, n₁))) = (φ (σ (r₂, n₂)), χ (σ (r₂, n₂))) := by
          ext
          · exact hφ₁.trans hφ₂.symm
          · rw [hAcol n₁ r₁ hr₁, hAcol n₂ r₂ hr₂, hc_eq]
        exact congrArg Prod.snd (hσ_inj (hφχ_inj hpair))
      calc
        #(s.filter fun n ↦ k ∈ t n) = #((s.filter fun n ↦ k ∈ t n).image c) :=
          (Finset.card_image_of_injOn hinj_c).symm
        _ ≤ #(Finset.univ : Finset (Fin M)) := Finset.card_le_card (Finset.subset_univ _)
        _ = M := by simp
    have hcount : M * #s ≤ M * #(s.biUnion t) := by
      calc
        M * #s = ∑ n ∈ s, #(t n) := by
          rw [Finset.sum_congr rfl fun n _ ↦ ht_card n, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ k ∈ s.biUnion t, #(s.filter fun n ↦ k ∈ t n) := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun hk ↦ ⟨⟨n, hn, hk⟩, hk⟩, fun h ↦ h.2⟩
        _ ≤ ∑ _k ∈ s.biUnion t, M := Finset.sum_le_sum hdeg
        _ = M * #(s.biUnion t) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_left hcount hM
  obtain ⟨Φ, hΦ_inj, hΦ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hchoose_r : ∀ n : ℕ, ∃ r ∈ A n, φ (σ (r, n)) = Φ n := fun n ↦
    Finset.mem_image.mp (hΦ_mem n)
  choose r hrA hΦ_eq using hchoose_r
  have hcopy_const : ∀ r₀ : Fin R, ∃ B₁ > (0 : ℝ), ∃ B₂ > (0 : ℝ),
      (∀ (F : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ n ∈ F, a n • u n‖ ≤ B₁ * ‖∑ n ∈ F, a n • u (σ (r₀, n))‖) ∧
      (∀ (F : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ n ∈ F, a n • u (σ (r₀, n))‖ ≤ B₂ * ‖∑ n ∈ F, a n • u n‖) := fun r₀ ↦ by
    obtain ⟨hd1, hd2⟩ := (NormedSpace.isQuasiEquivalentSeq_iff).mp (hσ_eq r₀)
    obtain ⟨B₂, hB₂0, hB₂⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hd1
    obtain ⟨B₁, hB₁0, hB₁⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hd2
    exact ⟨B₁, hB₁0, B₂, hB₂0, hB₁, hB₂⟩
  choose B₁ hB₁0 B₂ hB₂0 hB₁ hB₂ using hcopy_const
  let B₁max : ℝ := Finset.univ.sup' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ B₁
  let B₂max : ℝ := Finset.univ.sup' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ B₂
  have hB₁max_pos : 0 < B₁max := lt_of_lt_of_le (hB₁0 ⟨0, Nat.succ_pos _⟩)
    (Finset.le_sup' B₁ (Finset.mem_univ ⟨0, Nat.succ_pos _⟩))
  have hB₂max_pos : 0 < B₂max := lt_of_lt_of_le (hB₂0 ⟨0, Nat.succ_pos _⟩)
    (Finset.le_sup' B₂ (Finset.mem_univ ⟨0, Nat.succ_pos _⟩))
  obtain ⟨_, _, Ku, hKu1, hKu⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨_, _, Kv, hKv1, hKv⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff v ev).mp hv
  let P : Type := Fin R × Fin M
  have hKX_pos : 0 < KX := zero_lt_one.trans_le hX.one_le
  have hKY_pos : 0 < KY := zero_lt_one.trans_le hY.one_le
  have hKu_pos : 0 < Ku := zero_lt_one.trans_le hKu1
  have hKv_pos : 0 < Kv := zero_lt_one.trans_le hKv1
  have hKX0 : 0 ≤ KX := hKX_pos.le
  have hKY0 : 0 ≤ KY := hKY_pos.le
  have hP_pos : 0 < Fintype.card P := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact mul_pos (Nat.succ_pos _) hM
  have hpiece : ∀ (p : P) (F : Finset ℕ) (a : ℕ → 𝕜),
      (∀ n ∈ F, (r n, c n) = p) →
      ‖∑ n ∈ F, a n • u n‖ ≤ B₁max * C₁ * ‖∑ n ∈ F, a n • v (Φ n)‖ ∧
      ‖∑ n ∈ F, a n • v (Φ n)‖ ≤ C₂ * B₂max * ‖∑ n ∈ F, a n • u n‖ := by
    intro ⟨r₀, j₀⟩ F a hF
    let σF : Finset ℕ := F.image (fun n ↦ σ (r₀, n))
    let b : ℕ → 𝕜 := fun m ↦ if h : ∃ n ∈ F, σ (r₀, n) = m then a (Classical.choose h) else 0
    have hσ_r_inj : Injective (fun n : ℕ ↦ σ (r₀, n)) := fun n₁ n₂ h ↦
      congrArg Prod.snd (hσ_inj h)
    have hb : ∀ n ∈ F, b (σ (r₀, n)) = a n := fun n hn ↦ by
      have hex : ∃ k ∈ F, σ (r₀, k) = σ (r₀, n) := ⟨n, hn, rfl⟩
      simp only [b, hex, ↓reduceDIte]
      rw [hσ_r_inj (Classical.choose_spec hex).2]
    have hu_rew : (∑ m ∈ σF, b m • u m) = ∑ n ∈ F, a n • u (σ (r₀, n)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hσ_r_inj h)]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [hb n hn]
    have hv_rew : (∑ m ∈ σF, b m • v (φ m)) = ∑ n ∈ F, a n • v (Φ n) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hσ_r_inj h)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hrn : r n = r₀ := congrArg Prod.fst (hF n hn)
      rw [hb n hn, ← hrn, hΦ_eq n]
    have hχ_mem : ∀ m ∈ σF, χ m = j₀ := fun m hm ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hrn : r n = r₀ := congrArg Prod.fst (hF n hn)
      have hcn : c n = j₀ := congrArg Prod.snd (hF n hn)
      rw [← hrn, hAcol n (r n) (hrA n), hcn]
    obtain ⟨h1, h2⟩ := hcol_eq j₀ σF b hχ_mem
    rw [hu_rew, hv_rew] at h1 h2
    refine ⟨?_, ?_⟩
    · calc
        ‖∑ n ∈ F, a n • u n‖ ≤ B₁ r₀ * ‖∑ n ∈ F, a n • u (σ (r₀, n))‖ := hB₁ r₀ F a
        _ ≤ B₁max * ‖∑ n ∈ F, a n • u (σ (r₀, n))‖ :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' B₁ (Finset.mem_univ r₀)) (hX.norm_nonneg _)
        _ ≤ B₁max * (C₁ * ‖∑ n ∈ F, a n • v (Φ n)‖) :=
          mul_le_mul_of_nonneg_left h1 hB₁max_pos.le
        _ = B₁max * C₁ * ‖∑ n ∈ F, a n • v (Φ n)‖ := by ring
    · calc
        ‖∑ n ∈ F, a n • v (Φ n)‖ ≤ C₂ * ‖∑ n ∈ F, a n • u (σ (r₀, n))‖ := h2
        _ ≤ C₂ * (B₂ r₀ * ‖∑ n ∈ F, a n • u n‖) := mul_le_mul_of_nonneg_left (hB₂ r₀ F a) hC₂0.le
        _ ≤ C₂ * (B₂max * ‖∑ n ∈ F, a n • u n‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Finset.le_sup' B₂ (Finset.mem_univ r₀)) (hX.norm_nonneg _))
            hC₂0.le
        _ = C₂ * B₂max * ‖∑ n ∈ F, a n • u n‖ := by ring
  refine ⟨Φ, hΦ_inj, (NormedSpace.isQuasiEquivalentSeq_iff).mpr
    ⟨(NormedSpace.isQuasiDominatedBy_iff).mpr
      ⟨KX ^ Fintype.card P * (Fintype.card P : ℝ) * (B₁max * C₁ * Kv),
        by positivity, fun F a ↦ ?_⟩,
     (NormedSpace.isQuasiDominatedBy_iff).mpr
      ⟨KY ^ Fintype.card P * (Fintype.card P : ℝ) * (C₂ * B₂max * Ku),
        by positivity, fun F a ↦ ?_⟩⟩⟩
  · let y : Y := ∑ n ∈ F, a n • v (Φ n)
    have hsplit : (∑ n ∈ F, a n • u n) =
        ∑ p : P, ∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • u n := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    have hproj_v : ∀ p : P,
        ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • v (Φ n)‖ ≤ Kv * ‖y‖ := fun p ↦ by
      let Fp := F.filter (fun n ↦ (r n, c n) = p)
      have hrew : (∑ n ∈ Fp, a n • v (Φ n)) = ∑ m ∈ Fp.image Φ, ((1 : 𝕜) * ev m y) • v m := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        let g : ℕ → 𝕜 := fun m ↦ if h : ∃ k ∈ F, Φ k = m then a (Classical.choose h) else 0
        have hg : ∀ k ∈ F, g (Φ k) = a k := fun k hk ↦ by
          have hex : ∃ i ∈ F, Φ i = Φ k := ⟨k, hk, rfl⟩
          simp only [g, hex, ↓reduceDIte]
          rw [hΦ_inj (Classical.choose_spec hex).2]
        have hy_rew : y = ∑ m ∈ F.image Φ, g m • v m := by
          dsimp [y]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [hg k hk]
        have hnF : n ∈ F := (Finset.mem_filter.mp hn).1
        rw [hy_rew, hv.eval_sum, ite_eq_left (Finset.mem_image_of_mem Φ hnF), hg n hnF, one_mul]
      rw [hrew]
      exact hKv y (Fp.image Φ) (fun _ ↦ 1) (fun _ _ ↦ by simp)
    rw [hsplit]
    calc
      ‖∑ p : P, ∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • u n‖
          ≤ KX ^ #(Finset.univ : Finset P) *
              ∑ p : P, ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • u n‖ :=
            norm_sum_le_pow_mul_sum hX Finset.univ _
      _ ≤ KX ^ Fintype.card P * ∑ p : P, (B₁max * C₁ * Kv * ‖y‖) := by
          rw [Finset.card_univ]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (pow_nonneg hKX0 _)
          have hp := (hpiece p (F.filter fun n ↦ (r n, c n) = p) a
            (fun n hn ↦ (Finset.mem_filter.mp hn).2)).1
          calc
            ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • u n‖
                ≤ B₁max * C₁ * ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • v (Φ n)‖ := hp
            _ ≤ B₁max * C₁ * (Kv * ‖y‖) :=
                mul_le_mul_of_nonneg_left (hproj_v p) (mul_nonneg hB₁max_pos.le hC₁0.le)
            _ = B₁max * C₁ * Kv * ‖y‖ := by ring
      _ = KX ^ Fintype.card P * (Fintype.card P : ℝ) * (B₁max * C₁ * Kv) * ‖y‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · let x : X := ∑ n ∈ F, a n • u n
    have hsplit : (∑ n ∈ F, a n • v (Φ n)) =
        ∑ p : P, ∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • v (Φ n) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    have hproj_u : ∀ p : P,
        ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • u n‖ ≤ Ku * ‖x‖ := fun p ↦ by
      let Fp := F.filter (fun n ↦ (r n, c n) = p)
      have hrew : (∑ n ∈ Fp, a n • u n) = ∑ n ∈ Fp, ((1 : 𝕜) * eu n x) • u n :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [hu.eval_sum, ite_eq_left (Finset.mem_filter.mp hn).1, one_mul]
      rw [hrew]
      exact hKu x Fp (fun _ ↦ 1) (fun _ _ ↦ by simp)
    change ‖∑ n ∈ F, a n • v (Φ n)‖ ≤ _
    rw [hsplit]
    calc
      ‖∑ p : P, ∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • v (Φ n)‖
          ≤ KY ^ #(Finset.univ : Finset P) *
              ∑ p : P, ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • v (Φ n)‖ :=
            norm_sum_le_pow_mul_sum hY Finset.univ _
      _ ≤ KY ^ Fintype.card P * ∑ p : P, (C₂ * B₂max * Ku * ‖x‖) := by
          rw [Finset.card_univ]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (pow_nonneg hKY0 _)
          have hp := (hpiece p (F.filter fun n ↦ (r n, c n) = p) a
            (fun n hn ↦ (Finset.mem_filter.mp hn).2)).2
          calc
            ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • v (Φ n)‖
                ≤ C₂ * B₂max * ‖∑ n ∈ F.filter (fun n ↦ (r n, c n) = p), a n • u n‖ := hp
            _ ≤ C₂ * B₂max * (Ku * ‖x‖) :=
                mul_le_mul_of_nonneg_left (hproj_u p) (mul_nonneg hC₂0.le hB₂max_pos.le)
            _ = C₂ * B₂max * Ku * ‖x‖ := by ring
      _ = KY ^ Fintype.card P * (Fintype.card P : ℝ) * (C₂ * B₂max * Ku) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Combinatorics

/-! ### Section 2: Degree-1 and Degree-2 Kahane Inequalities -/

section Kahane

/-- Rademacher sign `Bool → ℝ` sending `true ↦ 1` and `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem radSign_true : radSign true = 1 := rfl

@[simp]
theorem radSign_false : radSign false = -1 := rfl

@[simp]
theorem abs_radSign (b : Bool) : |radSign b| = 1 := by cases b <;> simp [radSign]

theorem norm_radSign {𝕜 : Type*} [RCLike 𝕜] (b : Bool) : ‖(radSign b : 𝕜)‖ = 1 := by
  cases b <;> simp [radSign]

@[simp]
theorem radSign_mul_self (b : Bool) : radSign b * radSign b = 1 := by
  cases b <;> simp [radSign]

@[simp]
theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> simp [radSign]

private lemma norm_add_fourth_avg_le (A B : ℂ) :
    (‖A + B‖ ^ 4 + ‖A - B‖ ^ 4) / 2 ≤ ‖A‖ ^ 4 + 6 * ‖A‖ ^ 2 * ‖B‖ ^ 2 + ‖B‖ ^ 4 := by
  have h1 : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (A * starRingEnd ℂ B).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have h2 : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (A * starRingEnd ℂ B).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have hre : (A * starRingEnd ℂ B).re ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    have hle : |(A * starRingEnd ℂ B).re| ≤ ‖A‖ * ‖B‖ := by
      calc
        |(A * starRingEnd ℂ B).re| ≤ ‖A * starRingEnd ℂ B‖ := Complex.abs_re_le_norm _
        _ = ‖A‖ * ‖B‖ := by rw [norm_mul, RCLike.norm_conj]
    calc
      (A * starRingEnd ℂ B).re ^ 2 = |(A * starRingEnd ℂ B).re| ^ 2 := (sq_abs _).symm
      _ ≤ (‖A‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 := mul_pow _ _ 2
  have hpow : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by ring
  rw [hpow ‖A + B‖, hpow ‖A - B‖, h1, h2]
  nlinarith

private lemma norm_add_sq_avg (A B : ℂ) :
    (‖A + B‖ ^ 2 + ‖A - B‖ ^ 2) / 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_add, Complex.normSq_sub]
  ring

private lemma fin_bool_sum_split {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) :
    ∑ ε : Fin (N + 1) → Bool, f ε =
      ∑ ε' : Fin N → Bool, (f (Fin.cons true ε') + f (Fin.cons false ε')) := by
  let e : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (N + 1) ↦ Bool)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ε' _ ↦ ?_
  rw [Fintype.sum_bool]
  rfl

/-- Exact second moment and $L^4/L^2$ Khintchine inequality (constant `3`) for degree-1
complex Rademacher sums. -/
theorem khintchine_deg1_moments {N : ℕ} (b : Fin N → ℂ) :
    let L : (Fin N → Bool) → ℂ := fun ε ↦ ∑ i : Fin N, (radSign (ε i) : ℂ) * b i
    let avg : ((Fin N → Bool) → ℝ) → ℝ := fun g ↦
      ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, g ε
    avg (fun ε ↦ ‖L ε‖ ^ 2) = ∑ i : Fin N, ‖b i‖ ^ 2 ∧
    avg (fun ε ↦ ‖L ε‖ ^ 4) ≤ 3 * (avg (fun ε ↦ ‖L ε‖ ^ 2)) ^ 2 := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    intro L avg
    let b' : Fin N → ℂ := fun j ↦ b j.succ
    let L' : (Fin N → Bool) → ℂ := fun ε' ↦ ∑ j : Fin N, (radSign (ε' j) : ℂ) * b' j
    let avg' : ((Fin N → Bool) → ℝ) → ℝ := fun g ↦
      ((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, g ε'
    obtain ⟨h2', h4'⟩ := ih b'
    dsimp only at h2' h4'
    have hL_true : ∀ ε' : Fin N → Bool, L (Fin.cons true ε') = L' ε' + b 0 := fun ε' ↦ by
      dsimp only [L, L', b']
      rw [Fin.sum_univ_succ]
      simp [add_comm]
    have hL_false : ∀ ε' : Fin N → Bool, L (Fin.cons false ε') = L' ε' - b 0 := fun ε' ↦ by
      dsimp only [L, L', b']
      rw [Fin.sum_univ_succ]
      simp [sub_eq_add_neg, add_comm]
    have h2 : avg (fun ε ↦ ‖L ε‖ ^ 2) = avg' (fun ε' ↦ ‖L' ε'‖ ^ 2) + ‖b 0‖ ^ 2 := by
      dsimp only [avg, avg']
      rw [fin_bool_sum_split, pow_succ', mul_inv, mul_assoc]
      have hterm : ∀ ε' : Fin N → Bool,
          ‖L (Fin.cons true ε')‖ ^ 2 + ‖L (Fin.cons false ε')‖ ^ 2 =
            2 * (‖L' ε'‖ ^ 2 + ‖b 0‖ ^ 2) := fun ε' ↦ by
        rw [hL_true, hL_false]
        linarith [norm_add_sq_avg (L' ε') (b 0)]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    have h2_full : avg (fun ε ↦ ‖L ε‖ ^ 2) = ∑ i : Fin (N + 1), ‖b i‖ ^ 2 := by
      have h2'_eq : avg' (fun ε' ↦ ‖L' ε'‖ ^ 2) = ∑ j : Fin N, ‖b' j‖ ^ 2 := h2'
      rw [h2, h2'_eq, Fin.sum_univ_succ]; ring
    refine ⟨h2_full, ?_⟩
    have h4 : avg (fun ε ↦ ‖L ε‖ ^ 4) ≤
        avg' (fun ε' ↦ ‖L' ε'‖ ^ 4) +
          6 * avg' (fun ε' ↦ ‖L' ε'‖ ^ 2) * ‖b 0‖ ^ 2 + ‖b 0‖ ^ 4 := by
      dsimp only [avg, avg']
      rw [fin_bool_sum_split, pow_succ', mul_inv]
      have hterm : ∀ ε' : Fin N → Bool,
          (‖L (Fin.cons true ε')‖ ^ 4 + ‖L (Fin.cons false ε')‖ ^ 4) / 2 ≤
            ‖L' ε'‖ ^ 4 + 6 * ‖L' ε'‖ ^ 2 * ‖b 0‖ ^ 2 + ‖b 0‖ ^ 4 := fun ε' ↦ by
        rw [hL_true, hL_false]; exact norm_add_fourth_avg_le (L' ε') (b 0)
      have hsum := Finset.sum_le_sum fun ε' (_ : ε' ∈ Finset.univ) ↦ hterm ε'
      have hlhs : (∑ ε' : Fin N → Bool,
          (‖L (Fin.cons true ε')‖ ^ 4 + ‖L (Fin.cons false ε')‖ ^ 4) / 2) =
          (2 : ℝ)⁻¹ * ∑ ε' : Fin N → Bool,
            (‖L (Fin.cons true ε')‖ ^ 4 + ‖L (Fin.cons false ε')‖ ^ 4) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrhs : (∑ ε' : Fin N → Bool,
          (‖L' ε'‖ ^ 4 + 6 * ‖L' ε'‖ ^ 2 * ‖b 0‖ ^ 2 + ‖b 0‖ ^ 4)) =
          (∑ ε' : Fin N → Bool, ‖L' ε'‖ ^ 4) +
            6 * (∑ ε' : Fin N → Bool, ‖L' ε'‖ ^ 2) * ‖b 0‖ ^ 2 +
            (2 : ℝ) ^ N * ‖b 0‖ ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum, Finset.sum_mul]
      rw [hlhs, hrhs] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
      have hpow_ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      calc
        ((2 : ℝ)⁻¹ * ((2 : ℝ) ^ N)⁻¹) *
            ∑ ε' : Fin N → Bool, (‖L (Fin.cons true ε')‖ ^ 4 + ‖L (Fin.cons false ε')‖ ^ 4)
            = ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ)⁻¹ *
                ∑ ε' : Fin N → Bool,
                  (‖L (Fin.cons true ε')‖ ^ 4 + ‖L (Fin.cons false ε')‖ ^ 4)) := by ring
        _ ≤ ((2 : ℝ) ^ N)⁻¹ *
              ((∑ ε' : Fin N → Bool, ‖L' ε'‖ ^ 4) +
                6 * (∑ ε' : Fin N → Bool, ‖L' ε'‖ ^ 2) * ‖b 0‖ ^ 2 +
                (2 : ℝ) ^ N * ‖b 0‖ ^ 4) := hmul
        _ = ((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, ‖L' ε'‖ ^ 4 +
              6 * (((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, ‖L' ε'‖ ^ 2) * ‖b 0‖ ^ 2 +
              ‖b 0‖ ^ 4 := by field_simp [hpow_ne]
    have h4'_eq : avg' (fun ε' ↦ ‖L' ε'‖ ^ 4) ≤ 3 * (avg' (fun ε' ↦ ‖L' ε'‖ ^ 2)) ^ 2 := h4'
    rw [h2]
    have hnn : 0 ≤ ‖b 0‖ ^ 4 := by positivity
    nlinarith

/-- Degree-1 Khintchine $L^1$ lower bound with explicit constant `√3` for any `RCLike 𝕜`. -/
theorem khintchine_deg1_l1 {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → 𝕜) :
    Real.sqrt (∑ i : ι, ‖a i‖ ^ 2) ≤
      Real.sqrt 3 * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, ‖∑ i : ι, (radSign (ε i) : 𝕜) * a i‖) := by
  let N : ℕ := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let b : Fin N → ℂ := fun j ↦
    (RCLike.re (a (e j)) : ℂ) + (RCLike.im (a (e j)) : ℂ) * Complex.I
  have hnorm_b : ∀ j : Fin N, ‖b j‖ = ‖a (e j)‖ := fun j ↦ by
    have hsq : ‖b j‖ ^ 2 = ‖a (e j)‖ ^ 2 := by
      dsimp only [b]
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, sq, sq, ← RCLike.norm_sq_eq_def]
    nlinarith [norm_nonneg (b j), norm_nonneg (a (e j))]
  have hnorm_sum : ∀ ε : Fin N → Bool,
      ‖∑ j : Fin N, (radSign (ε j) : ℂ) * b j‖ =
        ‖∑ i : ι, (radSign (ε (e.symm i)) : 𝕜) * a i‖ := fun ε ↦ by
    have hre : (∑ j : Fin N, (radSign (ε j) : ℂ) * b j).re =
        RCLike.re (∑ i : ι, (radSign (ε (e.symm i)) : 𝕜) * a i) := by
      rw [Complex.re_sum, map_sum, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [b]
    have him : (∑ j : Fin N, (radSign (ε j) : ℂ) * b j).im =
        RCLike.im (∑ i : ι, (radSign (ε (e.symm i)) : 𝕜) * a i) := by
      rw [Complex.im_sum, map_sum, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [b]
    have hsq : ‖∑ j : Fin N, (radSign (ε j) : ℂ) * b j‖ ^ 2 =
        ‖∑ i : ι, (radSign (ε (e.symm i)) : 𝕜) * a i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def, hre, him]
    nlinarith [norm_nonneg (∑ j : Fin N, (radSign (ε j) : ℂ) * b j),
      norm_nonneg (∑ i : ι, (radSign (ε (e.symm i)) : 𝕜) * a i)]
  obtain ⟨h2, h4⟩ := khintchine_deg1_moments b
  dsimp only at h2 h4
  let L : (Fin N → Bool) → ℂ := fun ε ↦ ∑ j : Fin N, (radSign (ε j) : ℂ) * b j
  let A1 : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖L ε‖
  let A2 : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖L ε‖ ^ 2
  let A4 : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖L ε‖ ^ 4
  have hA2_moments : A2 = ∑ j : Fin N, ‖b j‖ ^ 2 := h2
  have hA4_moments : A4 ≤ 3 * A2 ^ 2 := h4
  have hA2_eq : A2 = ∑ i : ι, ‖a i‖ ^ 2 := by
    rw [hA2_moments, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hnorm_b j]
  have hA1_eq : A1 = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ ε : ι → Bool, ‖∑ i : ι, (radSign (ε i) : 𝕜) * a i‖ := by
    dsimp only [A1, L]; congr 1
    let eqBool : (Fin N → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
    rw [← Equiv.sum_comp eqBool]; exact Finset.sum_congr rfl fun ε _ ↦ hnorm_sum ε
  rw [← hA2_eq, ← hA1_eq]
  have hA1_nn : 0 ≤ A1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hA2_nn : 0 ≤ A2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA4_nn : 0 ≤ A4 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hholder : A2 ^ 3 ≤ A1 ^ 2 * A4 := by
    by_cases hA1_0 : A1 = 0
    · have hzero : ∀ ε : Fin N → Bool, ‖L ε‖ = 0 := by
        have hsum0 : ∑ ε : Fin N → Bool, ‖L ε‖ = 0 :=
          (mul_eq_zero.mp hA1_0).resolve_left (by positivity)
        intro ε
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hsum0 ε
          (Finset.mem_univ ε)
      have hA2_0 : A2 = 0 := by simp [A2, hzero]
      rw [hA2_0, hA1_0]; norm_num
    by_cases hA4_0 : A4 = 0
    · have hzero : ∀ ε : Fin N → Bool, ‖L ε‖ = 0 := by
        have hsum0 : ∑ ε : Fin N → Bool, ‖L ε‖ ^ 4 = 0 :=
          (mul_eq_zero.mp hA4_0).resolve_left (by positivity)
        intro ε
        exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ by positivity)).mp hsum0 ε (Finset.mem_univ ε))
      have hA2_0 : A2 = 0 := by simp [A2, hzero]
      rw [hA2_0, hA4_0]; norm_num
    have hA1_pos : 0 < A1 := lt_of_le_of_ne hA1_nn (Ne.symm hA1_0)
    have hA4_pos : 0 < A4 := lt_of_le_of_ne hA4_nn (Ne.symm hA4_0)
    have hyoung : ∀ x : ℝ, 0 ≤ x → ∀ s : ℝ, 0 < s →
        x ^ 2 ≤ (2 / 3 : ℝ) * (s⁻¹ * x) + (1 / 3 : ℝ) * (s ^ 2 * x ^ 4) := by
      intro x hx s hs
      have hdiff : 0 ≤ (s * x - 1) ^ 2 * (s * x + 2) := by positivity
      have hmul : 3 * (s * x) ≤ 2 + (s * x) ^ 3 := by nlinarith
      have hdiv : 3 * x ^ 2 ≤ 2 * (s⁻¹ * x) + s ^ 2 * x ^ 4 := by
        have h1 : s * (3 * x ^ 2) ≤ s * (2 * (s⁻¹ * x) + s ^ 2 * x ^ 4) := by
          have hrhs : s * (2 * (s⁻¹ * x) + s ^ 2 * x ^ 4) = (2 + (s * x) ^ 3) * x := by
            field_simp [hs.ne']
          rw [hrhs]; have h2 := mul_le_mul_of_nonneg_right hmul hx; linarith
        exact le_of_mul_le_mul_left h1 hs
      linarith
    set s : ℝ := (A1 / A4) ^ ((1 : ℝ) / 3)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hA1_pos hA4_pos) _
    have hsum_le : A2 ≤ (2 / 3 : ℝ) * (s⁻¹ * A1) + (1 / 3 : ℝ) * (s ^ 2 * A4) := by
      dsimp only [A2, A1, A4]
      have h1 : ∑ ε : Fin N → Bool, ‖L ε‖ ^ 2 ≤
          ∑ ε : Fin N → Bool,
            ((2 / 3 : ℝ) * (s⁻¹ * ‖L ε‖) + (1 / 3 : ℝ) * (s ^ 2 * ‖L ε‖ ^ 4)) :=
        Finset.sum_le_sum fun ε _ ↦ hyoung ‖L ε‖ (norm_nonneg _) s hs_pos
      have h2' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum] at h2'
      linarith
    have hs_cube : s ^ 3 = A1 / A4 := by
      dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hA1_nn hA4_nn)]
      norm_num
    have hrhs_eq : (2 / 3 : ℝ) * (s⁻¹ * A1) + (1 / 3 : ℝ) * (s ^ 2 * A4) = s⁻¹ * A1 := by
      have : s ^ 2 * A4 = s⁻¹ * A1 := by
        have h3 : s ^ 3 * A4 = A1 := by rw [hs_cube, div_mul_cancel₀ _ hA4_pos.ne']
        field_simp [hs_pos.ne']; linarith
      rw [this]; ring
    rw [hrhs_eq] at hsum_le
    calc
      A2 ^ 3 ≤ (s⁻¹ * A1) ^ 3 := pow_le_pow_left₀ hA2_nn hsum_le 3
      _ = (s ^ 3)⁻¹ * A1 ^ 3 := by rw [mul_pow, inv_pow]
      _ = (A1 / A4)⁻¹ * A1 ^ 3 := by rw [hs_cube]
      _ = A1 ^ 2 * A4 := by field_simp [hA1_pos.ne', hA4_pos.ne']
  have hsq_le : A2 ≤ 3 * A1 ^ 2 := by
    by_cases hA2_0 : A2 = 0
    · rw [hA2_0]; positivity
    have hA2_pos : 0 < A2 := lt_of_le_of_ne hA2_nn (Ne.symm hA2_0)
    have hcube : A2 ^ 3 ≤ 3 * A1 ^ 2 * A2 ^ 2 := by
      calc
        A2 ^ 3 ≤ A1 ^ 2 * A4 := hholder
        _ ≤ A1 ^ 2 * (3 * A2 ^ 2) := mul_le_mul_of_nonneg_left hA4_moments (sq_nonneg A1)
        _ = 3 * A1 ^ 2 * A2 ^ 2 := by ring
    nlinarith [sq_pos_of_pos hA2_pos]
  calc
    Real.sqrt A2 ≤ Real.sqrt (3 * A1 ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt 3 * A1 := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hA1_nn]

/-- **Degree-2 Complex Kahane Inequality (explicit constant `27`)**: for any `N : ℕ`,
`v₀ : ℂ`, and `w : Fin N → Fin N → ℂ`, the degree-2 Rademacher polynomial
`Q(ε) = v₀ + ∑ i < j, ε_i ε_j w_{i, j}` satisfies `E[‖Q‖^2] = ‖v₀‖^2 + ∑_{i<j} ‖w_{i,j}‖^2` and
`E[‖Q‖^4] ≤ 27 * (E[‖Q‖^2])^2`. -/
theorem kahane_deg2_moments {N : ℕ} (v₀ : ℂ) (w : Fin N → Fin N → ℂ) :
    let Q : (Fin N → Bool) → ℂ := fun ε ↦
      v₀ + ∑ i : Fin N, ∑ j : Fin N,
        if i < j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) * w i j else 0
    let avg : ((Fin N → Bool) → ℝ) → ℝ := fun g ↦
      ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, g ε
    avg (fun ε ↦ ‖Q ε‖ ^ 2) =
      ‖v₀‖ ^ 2 + ∑ i : Fin N, ∑ j : Fin N, (if i < j then ‖w i j‖ ^ 2 else 0) ∧
    avg (fun ε ↦ ‖Q ε‖ ^ 4) ≤ 27 * (avg (fun ε ↦ ‖Q ε‖ ^ 2)) ^ 2 := by
  induction N with
  | zero =>
    intro Q avg
    have hQ : ∀ ε : Fin 0 → Bool, Q ε = v₀ := fun ε ↦ by simp [Q]
    simp [avg, hQ]; nlinarith [sq_nonneg (‖v₀‖ ^ 2)]
  | succ N ih =>
    intro Q avg
    let w' : Fin N → Fin N → ℂ := fun i j ↦ w i.succ j.succ
    let b : Fin N → ℂ := fun j ↦ w 0 j.succ
    let A : (Fin N → Bool) → ℂ := fun ε' ↦
      v₀ + ∑ i : Fin N, ∑ j : Fin N,
        if i < j then ((radSign (ε' i) * radSign (ε' j) : ℝ) : ℂ) * w' i j else 0
    let B : (Fin N → Bool) → ℂ := fun ε' ↦ ∑ j : Fin N, (radSign (ε' j) : ℂ) * b j
    let avg' : ((Fin N → Bool) → ℝ) → ℝ := fun g ↦
      ((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, g ε'
    obtain ⟨hA2, hA4⟩ := ih w'
    obtain ⟨hB2, hB4⟩ := khintchine_deg1_moments b
    dsimp only at hA2 hA4 hB2 hB4
    have hsplit_Q : ∀ (s : Bool) (ε' : Fin N → Bool),
        Q (Fin.cons (α := fun _ ↦ Bool) s ε') = A ε' + (radSign s : ℂ) * B ε' := fun s ε' ↦ by
      dsimp only [Q, A, B, w', b]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ j : Fin (N + 1),
          if (0 : Fin (N + 1)) < j then
            ((radSign (Fin.cons (α := fun _ ↦ Bool) s ε' 0) *
              radSign (Fin.cons (α := fun _ ↦ Bool) s ε' j) : ℝ) : ℂ) * w 0 j
          else 0) = (radSign s : ℂ) * ∑ j : Fin N, (radSign (ε' j) : ℂ) * w 0 j.succ := by
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.cons_zero, Fin.cons_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left (Fin.succ_pos j)]; push_cast; ring
      have htail : (∑ i : Fin N, ∑ j : Fin (N + 1),
          if i.succ < j then
            ((radSign (Fin.cons (α := fun _ ↦ Bool) s ε' i.succ) *
              radSign (Fin.cons (α := fun _ ↦ Bool) s ε' j) : ℝ) : ℂ) * w i.succ j
          else 0) =
          ∑ i : Fin N, ∑ j : Fin N,
            if i < j then
              ((radSign (ε' i) * radSign (ε' j) : ℝ) : ℂ) * w i.succ j.succ
            else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_succ, ite_eq_right (Fin.not_lt_zero i.succ), zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.succ_lt_succ_iff, Fin.cons_succ]
      rw [h0, htail]; ring
    have hQ_true : ∀ ε' : Fin N → Bool,
        Q (Fin.cons (α := fun _ ↦ Bool) true ε') = A ε' + B ε' := fun ε' ↦ by
      rw [hsplit_Q true ε', radSign_true, Complex.ofReal_one, one_mul]
    have hQ_false : ∀ ε' : Fin N → Bool,
        Q (Fin.cons (α := fun _ ↦ Bool) false ε') = A ε' - B ε' := fun ε' ↦ by
      rw [hsplit_Q false ε', radSign_false, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        sub_eq_add_neg]
    have h2 : avg (fun ε ↦ ‖Q ε‖ ^ 2) =
        avg' (fun ε' ↦ ‖A ε'‖ ^ 2) + avg' (fun ε' ↦ ‖B ε'‖ ^ 2) := by
      dsimp only [avg, avg']
      rw [fin_bool_sum_split, pow_succ', mul_inv]
      have hterm : ∀ ε' : Fin N → Bool,
          ‖Q (Fin.cons (α := fun _ ↦ Bool) true ε')‖ ^ 2 +
              ‖Q (Fin.cons (α := fun _ ↦ Bool) false ε')‖ ^ 2 =
            2 * (‖A ε'‖ ^ 2 + ‖B ε'‖ ^ 2) := fun ε' ↦ by
        rw [hQ_true, hQ_false]; linarith [norm_add_sq_avg (A ε') (B ε')]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    have hA2_eq : avg' (fun ε' ↦ ‖A ε'‖ ^ 2) =
        ‖v₀‖ ^ 2 + ∑ i : Fin N, ∑ j : Fin N, (if i < j then ‖w' i j‖ ^ 2 else 0) := hA2
    have hB2_eq : avg' (fun ε' ↦ ‖B ε'‖ ^ 2) = ∑ j : Fin N, ‖b j‖ ^ 2 := hB2
    have hA4_eq : avg' (fun ε' ↦ ‖A ε'‖ ^ 4) ≤ 27 * (avg' (fun ε' ↦ ‖A ε'‖ ^ 2)) ^ 2 := hA4
    have hB4_eq : avg' (fun ε' ↦ ‖B ε'‖ ^ 4) ≤ 3 * (avg' (fun ε' ↦ ‖B ε'‖ ^ 2)) ^ 2 := hB4
    have h2_full : avg (fun ε ↦ ‖Q ε‖ ^ 2) =
        ‖v₀‖ ^ 2 + ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i < j then ‖w i j‖ ^ 2 else 0) := by
      rw [h2, hA2_eq, hB2_eq]
      have hsum_eq : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i < j then ‖w i j‖ ^ 2 else 0)) =
          (∑ j : Fin N, ‖b j‖ ^ 2) +
            ∑ i : Fin N, ∑ j : Fin N, (if i < j then ‖w' i j‖ ^ 2 else 0) := by
        rw [Fin.sum_univ_succ]; congr 1
        · rw [Fin.sum_univ_succ]; simp only [lt_self_iff_false, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left (Fin.succ_pos j)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_succ, ite_eq_right (Fin.not_lt_zero i.succ), zero_add]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [w']
      rw [hsum_eq]; ring
    refine ⟨h2_full, ?_⟩
    have h4 : avg (fun ε ↦ ‖Q ε‖ ^ 4) ≤
        avg' (fun ε' ↦ ‖A ε'‖ ^ 4) +
          6 * avg' (fun ε' ↦ ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2) + avg' (fun ε' ↦ ‖B ε'‖ ^ 4) := by
      dsimp only [avg, avg']
      rw [fin_bool_sum_split, pow_succ', mul_inv]
      have hterm : ∀ ε' : Fin N → Bool,
          (‖Q (Fin.cons (α := fun _ ↦ Bool) true ε')‖ ^ 4 +
              ‖Q (Fin.cons (α := fun _ ↦ Bool) false ε')‖ ^ 4) / 2 ≤
            ‖A ε'‖ ^ 4 + 6 * ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2 + ‖B ε'‖ ^ 4 := fun ε' ↦ by
        rw [hQ_true, hQ_false]; exact norm_add_fourth_avg_le (A ε') (B ε')
      have hsum := Finset.sum_le_sum fun ε' (_ : ε' ∈ Finset.univ) ↦ hterm ε'
      have hlhs : (∑ ε' : Fin N → Bool,
          (‖Q (Fin.cons (α := fun _ ↦ Bool) true ε')‖ ^ 4 +
            ‖Q (Fin.cons (α := fun _ ↦ Bool) false ε')‖ ^ 4) / 2) =
          (2 : ℝ)⁻¹ * ∑ ε' : Fin N → Bool,
            (‖Q (Fin.cons (α := fun _ ↦ Bool) true ε')‖ ^ 4 +
              ‖Q (Fin.cons (α := fun _ ↦ Bool) false ε')‖ ^ 4) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrhs : (∑ ε' : Fin N → Bool,
          (‖A ε'‖ ^ 4 + 6 * ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2 + ‖B ε'‖ ^ 4)) =
          (∑ ε' : Fin N → Bool, ‖A ε'‖ ^ 4) +
            6 * (∑ ε' : Fin N → Bool, ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2) +
            ∑ ε' : Fin N → Bool, ‖B ε'‖ ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlhs, hrhs] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
      linarith
    have hcs : avg' (fun ε' ↦ ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2) ^ 2 ≤
        avg' (fun ε' ↦ ‖A ε'‖ ^ 4) * avg' (fun ε' ↦ ‖B ε'‖ ^ 4) := by
      dsimp only [avg']
      have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
        (fun ε' ↦ ‖A ε'‖ ^ 2) (fun ε' ↦ ‖B ε'‖ ^ 2)
      have h4A : ∀ ε', (‖A ε'‖ ^ 2) ^ 2 = ‖A ε'‖ ^ 4 := fun _ ↦ by ring
      have h4B : ∀ ε', (‖B ε'‖ ^ 2) ^ 2 = ‖B ε'‖ ^ 4 := fun _ ↦ by ring
      simp_rw [h4A, h4B] at hsum_cs
      calc
        (((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2) ^ 2
            = (((2 : ℝ) ^ N)⁻¹) ^ 2 * (∑ ε' : Fin N → Bool, ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2) ^ 2 :=
              mul_pow _ _ 2
        _ ≤ (((2 : ℝ) ^ N)⁻¹) ^ 2 *
              ((∑ ε' : Fin N → Bool, ‖A ε'‖ ^ 4) * ∑ ε' : Fin N → Bool, ‖B ε'‖ ^ 4) :=
              mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
        _ = (((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, ‖A ε'‖ ^ 4) *
              (((2 : ℝ) ^ N)⁻¹ * ∑ ε' : Fin N → Bool, ‖B ε'‖ ^ 4) := by ring
    let xA := avg' (fun ε' ↦ ‖A ε'‖ ^ 2)
    let xB := avg' (fun ε' ↦ ‖B ε'‖ ^ 2)
    let xAB := avg' (fun ε' ↦ ‖A ε'‖ ^ 2 * ‖B ε'‖ ^ 2)
    have hxA_nn : 0 ≤ xA := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hxB_nn : 0 ≤ xB := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hxAB_nn : 0 ≤ xAB := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hAB_le : xAB ≤ 9 * xA * xB := by
      have hsq : xAB ^ 2 ≤ (9 * xA * xB) ^ 2 := by
        calc
          xAB ^ 2 ≤ avg' (fun ε' ↦ ‖A ε'‖ ^ 4) * avg' (fun ε' ↦ ‖B ε'‖ ^ 4) := hcs
          _ ≤ (27 * xA ^ 2) * (3 * xB ^ 2) :=
              mul_le_mul hA4_eq hB4_eq
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
                (by positivity)
          _ = (9 * xA * xB) ^ 2 := by ring
      nlinarith [mul_nonneg hxA_nn hxB_nn]
    rw [h2]; nlinarith [sq_nonneg xB]

/-- Degree-2 Complex Kahane $L^p$ lower bound (`0 < p < 2`) with explicit constant
`27 ^ ((2 - p) / 2)`. -/
theorem kahane_deg2_complex_rpow {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (v₀ : ℂ) (g : ι → ι → ℂ) :
    ‖v₀‖ ^ p ≤ (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ ε : ι → Bool, ‖v₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) * g i j else 0‖ ^ p) := by
  let N : ℕ := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let w : Fin N → Fin N → ℂ := fun a b ↦ g (e a) (e b) + g (e b) (e a)
  let Q : (Fin N → Bool) → ℂ := fun ε ↦
    v₀ + ∑ a : Fin N, ∑ b : Fin N,
      if a < b then ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * w a b else 0
  have hQ_eq : ∀ ε : Fin N → Bool,
      Q ε = v₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε (e.symm i)) * radSign (ε (e.symm j)) : ℝ) : ℂ) * g i j
        else 0 := fun ε ↦ by
    dsimp only [Q, w]; congr 1
    rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e, Equiv.symm_apply_apply]
    have hsplit : ∀ a : Fin N,
        (∑ b : Fin N, if e a ≠ e b then
            ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * g (e a) (e b) else 0) =
          (∑ b : Fin N, if a < b then
            ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * g (e a) (e b) else 0) +
          ∑ b : Fin N, if b < a then
            ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * g (e a) (e b) else 0 := fun a ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [ite_eq_left (e.injective.ne hab.ne), ite_eq_left hab, ite_eq_right hab.asymm, add_zero]
      · simp
      · rw [ite_eq_left (e.injective.ne hba.ne'), ite_eq_right hba.asymm, ite_eq_left hba, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin N, ∑ b : Fin N, if b < a then
          ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * g (e a) (e b) else 0) =
        ∑ a : Fin N, ∑ b : Fin N, if a < b then
          ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * g (e b) (e a) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a < b
      · rw [ite_eq_left hab, ite_eq_left hab, mul_comm (radSign (ε b))]
      · rw [ite_eq_right hab, ite_eq_right hab]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a < b
    · rw [ite_eq_left hab, ite_eq_left hab, ite_eq_left hab]; ring
    · rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right hab, add_zero]
  obtain ⟨h2, h4⟩ := kahane_deg2_moments v₀ w
  dsimp only at h2 h4
  let Ap : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖Q ε‖ ^ p
  let A2 : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖Q ε‖ ^ 2
  let A4 : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖Q ε‖ ^ 4
  have hA2_moments : A2 =
      ‖v₀‖ ^ 2 + ∑ i : Fin N, ∑ j : Fin N, (if i < j then ‖w i j‖ ^ 2 else 0) := h2
  have hA4_moments : A4 ≤ 27 * A2 ^ 2 := h4
  have hAp_eq : Ap = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ ε : ι → Bool, ‖v₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) * g i j else 0‖ ^ p := by
    dsimp only [Ap]; congr 1
    let eqBool : (Fin N → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
    rw [← Equiv.sum_comp eqBool]; exact Finset.sum_congr rfl fun ε _ ↦ by rw [hQ_eq ε]; rfl
  rw [← hAp_eq]
  have hv0_le_A2 : ‖v₀‖ ^ 2 ≤ A2 := by
    rw [hA2_moments]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity)
  have hAp_nn : 0 ≤ Ap :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hA2_nn : 0 ≤ A2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA4_nn : 0 ≤ A4 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  by_cases hA2_0 : A2 = 0
  · have hv0_0 : ‖v₀‖ = 0 := by
      have : ‖v₀‖ ^ 2 ≤ 0 := hA2_0 ▸ hv0_le_A2
      nlinarith [norm_nonneg v₀]
    rw [hv0_0, Real.zero_rpow hp0.ne']; exact mul_nonneg (by positivity) hAp_nn
  have hA2_pos : 0 < A2 := lt_of_le_of_ne hA2_nn (Ne.symm hA2_0)
  by_cases hAp_0 : Ap = 0
  · have hzero : ∀ ε : Fin N → Bool, ‖Q ε‖ = 0 := by
      have hsum0 : ∑ ε : Fin N → Bool, ‖Q ε‖ ^ p = 0 :=
        (mul_eq_zero.mp hAp_0).resolve_left (by positivity)
      intro ε
      have hp0' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).mp hsum0 ε (Finset.mem_univ ε)
      exact (Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hp0'
    exact (hA2_0 (by simp [A2, hzero])).elim
  have hAp_pos : 0 < Ap := lt_of_le_of_ne hAp_nn (Ne.symm hAp_0)
  by_cases hA4_0 : A4 = 0
  · have hzero : ∀ ε : Fin N → Bool, ‖Q ε‖ = 0 := by
      have hsum0 : ∑ ε : Fin N → Bool, ‖Q ε‖ ^ 4 = 0 :=
        (mul_eq_zero.mp hA4_0).resolve_left (by positivity)
      intro ε
      exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ by positivity)).mp hsum0 ε (Finset.mem_univ ε))
    exact (hA2_0 (by simp [A2, hzero])).elim
  have hA4_pos : 0 < A4 := lt_of_le_of_ne hA4_nn (Ne.symm hA4_0)
  set θ : ℝ := 2 / (4 - p)
  have h4p : 0 < 4 - p := by linarith
  have hθ_pos : 0 < θ := div_pos two_pos h4p
  have h1θ_pos : 0 < 1 - θ := by
    have : 1 - θ = (2 - p) / (4 - p) := by dsimp [θ]; field_simp [h4p.ne']; ring
    rw [this]; exact div_pos (by linarith) h4p
  have hholder : A2 ≤ Ap ^ θ * A4 ^ (1 - θ) := by
    set u : ℝ := Ap ^ θ * A4 ^ (1 - θ)
    have hu_pos : 0 < u := mul_pos (Real.rpow_pos_of_pos hAp_pos _) (Real.rpow_pos_of_pos hA4_pos _)
    have hpt : ∀ ε : Fin N → Bool,
        ‖Q ε‖ ^ 2 / u ≤ θ * (‖Q ε‖ ^ p / Ap) + (1 - θ) * (‖Q ε‖ ^ 4 / A4) := fun ε ↦ by
      have hL : ‖Q ε‖ ^ 2 / u = (‖Q ε‖ ^ p / Ap) ^ θ * (‖Q ε‖ ^ 4 / A4) ^ (1 - θ) := by
        rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) hAp_pos.le,
          Real.div_rpow (by positivity) hA4_pos.le,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖Q ε‖ 4,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖Q ε‖ 2]
        have hmul_div : ∀ a b c d : ℝ, (a / b) * (c / d) = (a * c) / (b * d) := fun _ _ _ _ ↦ by
          ring
        rw [hmul_div, ← Real.rpow_add' (norm_nonneg _)]
        · congr 2; dsimp only [θ]; push_cast; field_simp [h4p.ne']; ring
        · have : p * θ + (4 : ℝ) * (1 - θ) = 2 := by dsimp only [θ]; field_simp [h4p.ne']; ring
          rw [Nat.cast_ofNat, this]; norm_num
      rw [hL]
      exact Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_pos.le
        (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hAp_pos.le)
        (div_nonneg (by positivity) hA4_pos.le) (by ring)
    have hsum := Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) ↦ hpt ε
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
    have hdiv_L : ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, ‖Q ε‖ ^ 2 / u = A2 / u := by
      dsimp only [A2]; rw [← Finset.sum_div]; ring
    have hdiv_R : ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool,
        (θ * (‖Q ε‖ ^ p / Ap) + (1 - θ) * (‖Q ε‖ ^ 4 / A4)) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_div]
      have h1 : ((2 : ℝ) ^ N)⁻¹ * (θ * ((∑ ε : Fin N → Bool, ‖Q ε‖ ^ p) / Ap) +
          (1 - θ) * ((∑ ε : Fin N → Bool, ‖Q ε‖ ^ 4) / A4)) =
          θ * (Ap / Ap) + (1 - θ) * (A4 / A4) := by dsimp only [Ap, A4]; ring
      rw [h1, div_self hAp_pos.ne', div_self hA4_pos.ne']; ring
    rw [hdiv_L, hdiv_R, div_le_one hu_pos] at hmul; exact hmul
  have hA2_bound : A2 ^ (p / 2) ≤ (27 : ℝ) ^ ((2 - p) / 2) * Ap := by
    have hstep : A2 ≤ Ap ^ θ * ((27 : ℝ) * A2 ^ 2) ^ (1 - θ) :=
      hholder.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hA4_nn hA4_moments h1θ_pos.le) (Real.rpow_nonneg hAp_nn _))
    rw [Real.mul_rpow (by norm_num) (sq_nonneg A2), ← Real.rpow_natCast A2 2,
      ← Real.rpow_mul hA2_nn, Nat.cast_ofNat] at hstep
    have hpow_A2 : A2 ^ (1 - 2 * (1 - θ)) ≤ (27 : ℝ) ^ (1 - θ) * Ap ^ θ := by
      have hpos_rhs : 0 < A2 ^ ((2 : ℝ) * (1 - θ)) := Real.rpow_pos_of_pos hA2_pos _
      rw [Real.rpow_sub hA2_pos, Real.rpow_one, div_le_iff₀ hpos_rhs]
      exact hstep.trans_eq (by ring)
    have hexp_eq : 1 - 2 * (1 - θ) = (p / 2) * θ := by dsimp only [θ]; field_simp [h4p.ne']; ring
    rw [hexp_eq] at hpow_A2
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hA2_nn _) hpow_A2 (inv_pos.mpr hθ_pos).le
    rw [← Real.rpow_mul hA2_nn, mul_inv_cancel_right₀ hθ_pos.ne',
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hAp_nn _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hAp_nn,
      mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one] at hraise
    have h27exp : (1 - θ) * θ⁻¹ = (2 - p) / 2 := by dsimp only [θ]; field_simp [h4p.ne']; ring
    rwa [h27exp] at hraise
  calc
    ‖v₀‖ ^ p = (‖v₀‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖v₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    _ ≤ A2 ^ (p / 2) := Real.rpow_le_rpow (sq_nonneg _) hv0_le_A2 (by positivity)
    _ ≤ (27 : ℝ) ^ ((2 - p) / 2) * Ap := hA2_bound

/-- **Pointwise Degree-2 Kahane Inequality in `PolydiscHardy p d`** (`0 < p < 2`):
for any finite index type `ι`, `g₀ : PolydiscHardy p d`, and `g : ι → ι → PolydiscHardy p d`,
`‖g₀‖ ^ p ≤ 27 ^ ((2 - p) / 2) * E_ε ‖g₀ + ∑_{i ≠ j} ε_i ε_j • g i j‖ ^ p`. -/
theorem kahane_deg2_polydiscHardy {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p < 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g₀ : PolydiscHardy p d) (g : ι → ι → PolydiscHardy p d) :
    ‖g₀‖ ^ p ≤ (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ ε : ι → Bool, ‖g₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) • g i j else 0‖ ^ p) := by
  have hp0 : 0 < p := Fact.out
  let Q : (ι → Bool) → PolydiscHardy p d := fun ε ↦
    g₀ + ∑ i : ι, ∑ j : ι,
      if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) • g i j else 0
  have hQ_apply : ∀ (ε : ι → Bool) (z : Fin d → ℂ),
      Q ε z = g₀ z + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) * g i j z else 0 := by
    intro ε z
    have hsum_apply : ∀ (s : Finset ι) (f : ι → PolydiscHardy p d),
        (∑ a ∈ s, f a) z = ∑ a ∈ s, f a z := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PolydiscHardy.add_apply, ih]
    dsimp only [Q]
    rw [PolydiscHardy.add_apply, hsum_apply Finset.univ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_apply Finset.univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij, PolydiscHardy.smul_apply]
    · rw [ite_eq_right hij, ite_eq_right hij, PolydiscHardy.zero_apply]
  rw [PolydiscHardy.norm_rpow_eq_iSup]
  have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
  have hint_g0 : Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦
      ‖g₀ (polydiscRadialPoint r θ)‖ ^ p) (polydiscTorusMeasure d) :=
    (((g₀.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
      (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦
      Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Q : ∀ ε : ι → Bool, Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦
      ‖Q ε (polydiscRadialPoint r θ)‖ ^ p) (polydiscTorusMeasure d) := fun ε ↦
    ((((Q ε).continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
      (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦
      Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
      ‖g₀ (polydiscRadialPoint r θ)‖ ^ p ≤
        (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ ε : ι → Bool, ‖Q ε (polydiscRadialPoint r θ)‖ ^ p) := fun θ ↦ by
    simpa only [← hQ_apply] using
      kahane_deg2_complex_rpow hp0 hp2 (g₀ (polydiscRadialPoint r θ))
        (fun i j ↦ g i j (polydiscRadialPoint r θ))
  have hint_rhs : Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦
      (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, ‖Q ε (polydiscRadialPoint r θ)‖ ^ p)) (polydiscTorusMeasure d) :=
    ((integrable_finsetSum Finset.univ fun ε _ ↦ hint_Q ε).const_mul _).const_mul _
  calc
    polydiscRadialMean p g₀ r
        = ∫ θ, ‖g₀ (polydiscRadialPoint r θ)‖ ^ p ∂(polydiscTorusMeasure d) := by
          rw [polydiscRadialMean_def]
    _ ≤ ∫ θ, (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ ε : ι → Bool, ‖Q ε (polydiscRadialPoint r θ)‖ ^ p) ∂(polydiscTorusMeasure d) :=
        integral_mono hint_g0 hint_rhs hpt
    _ = (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ ε : ι → Bool, polydiscRadialMean p (Q ε) r) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun ε _ ↦ hint_Q ε]
        simp_rw [polydiscRadialMean_def]
    _ ≤ (27 : ℝ) ^ ((2 - p) / 2) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ ε : ι → Bool, ‖Q ε‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ε _ ↦ PolydiscHardy.polydiscRadialMean_le_norm_rpow (Q ε) hr)
          (by positivity)) (by positivity)

end Kahane

/-! ### Section 3: Diagonal $\ell^1$-Envelope Domination -/

section DiagonalL1Envelope

/-- **Diagonal $\ell^1$-envelope domination**: if `(z, ez)` is a normalized quasi-unconditional
basis of a quasi-normed space `Z`, `(e, ee)` is a normalized quasi-unconditional basis of `X`
satisfying `ℓ^1`-domination, and `T : Z →L[𝕜] X`, `S : X →L[𝕜] Z` satisfy
`c₀ ≤ ‖ez n (S (T (z n)))‖` for all `n ∈ A`, then `(z_n)_{n ∈ A}` is `ℓ^1`-dominated. -/
theorem exists_sum_norm_le_of_diagonal_l1_factor {𝕜 X Z : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    [AddCommGroup Z] [Module 𝕜 Z] [Norm Z] [UniformSpace Z] [Bornology Z]
    {KX KZ : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    {e : ℕ → X} {ee : ℕ → (X →L[𝕜] 𝕜)} (he : NormedSpace.IsNormalizedQuasiUnconditionalBasis e ee)
    {C_l1 : ℝ} (hC_l1_pos : 0 < C_l1)
    (hl1 : ∀ (G : Finset ℕ) (b : ℕ → 𝕜), ∑ k ∈ G, ‖b k‖ ≤ C_l1 * ‖∑ k ∈ G, b k • e k‖)
    {z : ℕ → Z} {ez : ℕ → (Z →L[𝕜] 𝕜)} (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    (T : Z →L[𝕜] X) (S : X →L[𝕜] Z)
    (A : Set ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdiag : ∀ n ∈ A, c₀ ≤ ‖ez n (S (T (z n)))‖) :
    ∃ C_env : ℝ, 0 < C_env ∧ ∀ (F : Finset ℕ) (a : ℕ → 𝕜), (F : Set ℕ) ⊆ A →
      ∑ n ∈ F, ‖a n‖ ≤ C_env * ‖∑ n ∈ F, a n • z n‖ := by
  classical
  obtain ⟨he_ub, he_norm⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff e ee).mp he
  obtain ⟨hz_ub, hz_norm⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨_, he_hasSum, Ke, hKe1, hKe⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff e ee).mp he_ub
  obtain ⟨_, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  obtain ⟨CT, hCT_pos, hCT_op⟩ := hZ.exists_pos_hasQuasiOpBound hX T
  obtain ⟨CS, hCS_pos, hCS_op⟩ := hX.exists_pos_hasQuasiOpBound hZ S
  have hCT : ∀ v : Z, ‖T v‖ ≤ CT * ‖v‖ := ((NormedSpace.hasQuasiOpBound_iff T CT).mp hCT_op).2
  have hCS : ∀ x : X, ‖S x‖ ≤ CS * ‖x‖ := ((NormedSpace.hasQuasiOpBound_iff S CS).mp hCS_op).2
  have hKe_pos : 0 < Ke := zero_lt_one.trans_le hKe1
  have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
  -- Coordinate functional bound on normalized basis: ‖ez n v‖ ≤ Kz * ‖v‖
  have hez_bd : ∀ (n : ℕ) (v : Z), ‖ez n v‖ ≤ Kz * ‖v‖ := fun n v ↦ by
    have h1 := hKz v {n} (fun _ ↦ 1) (fun _ _ ↦ by simp)
    simpa only [Finset.sum_singleton, one_mul, hZ.norm_smul, hz_norm n, mul_one] using h1
  -- Finite partial-sum l1 bound on X for any x : X
  have hX_l1 : ∀ (G : Finset ℕ) (x : X), ∑ k ∈ G, ‖ee k x‖ ≤ C_l1 * Ke * ‖x‖ := fun G x ↦ by
    calc
      ∑ k ∈ G, ‖ee k x‖ ≤ C_l1 * ‖∑ k ∈ G, ee k x • e k‖ := hl1 G (fun k ↦ ee k x)
      _ = C_l1 * ‖∑ k ∈ G, ((1 : 𝕜) * ee k x) • e k‖ := by simp_rw [one_mul]
      _ ≤ C_l1 * (Ke * ‖x‖) := mul_le_mul_of_nonneg_left
          (hKe x G (fun _ ↦ 1) (fun _ _ ↦ by simp)) hC_l1_pos.le
      _ = C_l1 * Ke * ‖x‖ := by ring
  -- Helper: for any finite F ⊆ A, there exists finite J such that ∀ n ∈ F, c₀/2 ≤ ‖∑ k ∈ J, ...‖
  have hex_cut : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → ∃ J : Finset ℕ, ∀ n ∈ F,
      c₀ / 2 ≤ ‖∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))‖ := fun F hFA ↦ by
    have hreach : ∀ n ∈ F, ∃ J₀ : Finset ℕ, ∀ J : Finset ℕ, J₀ ⊆ J →
        c₀ / 2 ≤ ‖∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))‖ := fun n hn ↦ by
      have hhas : HasSum (fun k ↦ ee k (T (z n)) * ez n (S (e k))) (ez n (S (T (z n)))) := by
        have h1 := (he_hasSum (T (z n))).mapL ((ez n).comp S)
        simpa only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul] using h1
      have hlim : Tendsto (fun J : Finset ℕ ↦ ‖∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))‖)
          atTop (𝓝 ‖ez n (S (T (z n)))‖) := hhas.norm
      have hlt : c₀ / 2 < ‖ez n (S (T (z n)))‖ :=
        lt_of_lt_of_le (half_lt_self hc₀) (hdiag n (hFA hn))
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hlt))
      exact ⟨J₀, fun J hJ ↦ (hJ₀ J hJ).le⟩
    choose Jf hJf using hreach
    refine ⟨F.attach.biUnion (fun n ↦ Jf n.1 n.2), fun n hn ↦ ?_⟩
    exact hJf n hn _ (Finset.subset_biUnion_of_mem (fun m : F ↦ Jf m.1 m.2)
      (Finset.mem_attach F ⟨n, hn⟩))
  -- Step 1: uniform l2 column bound on s_{n, k} = ez n (S (e k))
  set δ₀ : ℝ := c₀ / (2 * Kz * CS)
  have hδ₀_pos : 0 < δ₀ := div_pos hc₀ (by positivity)
  set M₀ : ℝ := C_l1 * Ke * CT * Kz * CS
  have hM₀_pos : 0 < M₀ := by positivity
  set Cs : ℝ := Real.sqrt 3 * M₀ / δ₀
  have hCs_pos : 0 < Cs := div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hM₀_pos) hδ₀_pos
  have hcol_l2 : ∀ (k : ℕ) (F : Finset ℕ), (F : Set ℕ) ⊆ A →
      Real.sqrt (∑ n ∈ F, ‖ez n (S (e k))‖ ^ 2) ≤ Cs := by
    intro k F hFA
    obtain ⟨J, hJ⟩ := hex_cut F hFA
    have ht_l1 : ∀ n ∈ F, δ₀ ≤ ∑ j ∈ J, ‖ee j (T (z n))‖ := fun n hn ↦ by
      have h1 : c₀ / 2 ≤ ∑ j ∈ J, ‖ee j (T (z n)) * ez n (S (e j))‖ :=
        (hJ n hn).trans (norm_sum_le _ _)
      have h2 : ∑ j ∈ J, ‖ee j (T (z n)) * ez n (S (e j))‖ ≤
          (Kz * CS) * ∑ j ∈ J, ‖ee j (T (z n))‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        have hsj : ‖ez n (S (e j))‖ ≤ Kz * CS := by
          calc
            ‖ez n (S (e j))‖ ≤ Kz * ‖S (e j)‖ := hez_bd n _
            _ ≤ Kz * (CS * ‖e j‖) := mul_le_mul_of_nonneg_left (hCS (e j)) hKz_pos.le
            _ = Kz * CS := by rw [he_norm j, mul_one]
        calc
          ‖ee j (T (z n))‖ * ‖ez n (S (e j))‖ ≤ ‖ee j (T (z n))‖ * (Kz * CS) :=
            mul_le_mul_of_nonneg_left hsj (norm_nonneg _)
          _ = Kz * CS * ‖ee j (T (z n))‖ := by ring
      rw [show δ₀ = (c₀ / 2) / (Kz * CS) by dsimp [δ₀]; ring,
        div_le_iff₀ (mul_pos hKz_pos hCS_pos)]
      linarith
    -- Minkowski inequality in EuclideanSpace ℝ F
    let w : ℕ → EuclideanSpace ℝ F := fun j ↦
      WithLp.toLp 2 (fun n : F ↦ ‖ez n.1 (S (e k))‖ * ‖ee j (T (z n.1))‖)
    have hnorm_w : ∀ j : ℕ, ‖w j‖ =
        Real.sqrt (∑ n : F, ‖ez n.1 (S (e k)) * ee j (T (z n.1))‖ ^ 2) := fun j ↦ by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change ‖‖ez n.1 (S (e k))‖ * ‖ee j (T (z n.1))‖‖ ^ 2 = _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul]
    have hnorm_sum_w : δ₀ * Real.sqrt (∑ n ∈ F, ‖ez n (S (e k))‖ ^ 2) ≤ ‖∑ j ∈ J, w j‖ := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hδ₀_pos.le, ← Real.sqrt_mul (sq_nonneg δ₀)]
      refine Real.sqrt_le_sqrt ?_
      rw [Finset.mul_sum, ← Finset.sum_attach F]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have happ_gen : ∀ s : Finset ℕ,
          (∑ j ∈ s, w j) n = ∑ j ∈ s, ‖ez n.1 (S (e k))‖ * ‖ee j (T (z n.1))‖ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, PiLp.add_apply, ih]
      have happ := happ_gen J
      rw [happ, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← Finset.mul_sum]
      calc
        δ₀ ^ 2 * ‖ez n.1 (S (e k))‖ ^ 2 = (‖ez n.1 (S (e k))‖ * δ₀) ^ 2 := by ring
        _ ≤ (‖ez n.1 (S (e k))‖ * ∑ j ∈ J, ‖ee j (T (z n.1))‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hδ₀_pos.le)
            (mul_le_mul_of_nonneg_left (ht_l1 n.1 n.2) (norm_nonneg _)) 2
    have hsum_w_le : ∑ j ∈ J, ‖w j‖ ≤ Real.sqrt 3 * M₀ := by
      have hkhin : ∀ j ∈ J, ‖w j‖ ≤ Real.sqrt 3 * (((2 : ℝ) ^ Fintype.card F)⁻¹ *
          ∑ ε : F → Bool, ‖∑ n : F, (radSign (ε n) : 𝕜) *
            (ez n.1 (S (e k)) * ee j (T (z n.1)))‖) := fun j _ ↦ by
        rw [hnorm_w j]
        exact khintchine_deg1_l1 (fun n : F ↦ ez n.1 (S (e k)) * ee j (T (z n.1)))
      have hsum1 := Finset.sum_le_sum hkhin
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hsum1
      have hper_eps : ∀ ε : F → Bool,
          ∑ j ∈ J, ‖∑ n : F, (radSign (ε n) : 𝕜) *
            (ez n.1 (S (e k)) * ee j (T (z n.1)))‖ ≤ M₀ := by
        intro ε
        let β : ℕ → 𝕜 := fun n ↦ if h : n ∈ F then (radSign (ε ⟨n, h⟩) : 𝕜) else 0
        have hβ : ∀ n ∈ F, ‖β n‖ ≤ 1 := fun n hn ↦ by simp [β, hn]
        let vε : Z := ∑ n ∈ F, (β n * ez n (S (e k))) • z n
        have hvε_bd : ‖vε‖ ≤ Kz * CS := by
          calc
            ‖vε‖ ≤ Kz * ‖S (e k)‖ := hKz (S (e k)) F β hβ
            _ ≤ Kz * (CS * ‖e k‖) := mul_le_mul_of_nonneg_left (hCS (e k)) hKz_pos.le
            _ = Kz * CS := by rw [he_norm k, mul_one]
        have heq_j : ∀ j ∈ J,
            ee j (T vε) =
              ∑ n : F, (radSign (ε n) : 𝕜) *
                (ez n.1 (S (e k)) * ee j (T (z n.1))) := fun j _ ↦ by
          dsimp only [vε]
          rw [map_sum, map_sum, ← Finset.sum_attach F]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul]
          simp only [β, n.2, ↓reduceDIte]
          ring
        calc
          ∑ j ∈ J, ‖∑ n : F, (radSign (ε n) : 𝕜) * (ez n.1 (S (e k)) * ee j (T (z n.1)))‖
              = ∑ j ∈ J, ‖ee j (T vε)‖ :=
                Finset.sum_congr rfl fun j hj ↦ by rw [heq_j j hj]
          _ ≤ C_l1 * Ke * ‖T vε‖ := hX_l1 J (T vε)
          _ ≤ C_l1 * Ke * (CT * ‖vε‖) :=
              mul_le_mul_of_nonneg_left (hCT vε) (mul_nonneg hC_l1_pos.le hKe_pos.le)
          _ ≤ C_l1 * Ke * (CT * (Kz * CS)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvε_bd hCT_pos.le)
                (mul_nonneg hC_l1_pos.le hKe_pos.le)
          _ = M₀ := by dsimp [M₀]; ring
      have havg_le : ((2 : ℝ) ^ Fintype.card F)⁻¹ *
          ∑ ε : F → Bool, ∑ j ∈ J,
            ‖∑ n : F, (radSign (ε n) : 𝕜) * (ez n.1 (S (e k)) * ee j (T (z n.1)))‖ ≤ M₀ := by
        calc
          ((2 : ℝ) ^ Fintype.card F)⁻¹ * ∑ ε : F → Bool, _
              ≤ ((2 : ℝ) ^ Fintype.card F)⁻¹ * ∑ _ε : F → Bool, M₀ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hper_eps ε) (by positivity)
          _ = M₀ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              field_simp
      exact hsum1.trans (mul_le_mul_of_nonneg_left havg_le (Real.sqrt_nonneg _))
    rw [le_div_iff₀ hδ₀_pos, mul_comm]
    exact hnorm_sum_w.trans ((norm_sum_le J w).trans hsum_w_le)
  -- Step 2: Cauchy-Schwarz + 1D Khintchine yields l1 domination on F ⊆ A
  refine ⟨2 * Cs * Real.sqrt 3 * C_l1 * Ke * CT * Kz / c₀, by positivity, fun F a hFA ↦ ?_⟩
  obtain ⟨K, hK⟩ := hex_cut F hFA
  let f : Z := ∑ n ∈ F, a n • z n
  have hlhs : (c₀ / 2) * ∑ n ∈ F, ‖a n‖ ≤
      ∑ k ∈ K, ∑ n ∈ F, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖ := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    calc
      c₀ / 2 * ‖a n‖ ≤ ‖∑ k ∈ K, ee k (T (z n)) * ez n (S (e k))‖ * ‖a n‖ :=
        mul_le_mul_of_nonneg_right (hK n hn) (norm_nonneg _)
      _ ≤ (∑ k ∈ K, ‖ee k (T (z n)) * ez n (S (e k))‖) * ‖a n‖ :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ k ∈ K, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_mul]; ring
  have hcs_k : ∀ k ∈ K,
      ∑ n ∈ F, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖ ≤
        Cs * Real.sqrt (∑ n ∈ F, ‖a n * ee k (T (z n))‖ ^ 2) := fun k _ ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq F (fun n ↦ ‖ez n (S (e k))‖)
      (fun n ↦ ‖a n * ee k (T (z n))‖)
    have h2 : ∑ n ∈ F, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖ ≤
        Real.sqrt (∑ n ∈ F, ‖ez n (S (e k))‖ ^ 2) *
          Real.sqrt (∑ n ∈ F, ‖a n * ee k (T (z n))‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm.le.trans (Real.sqrt_le_sqrt h1)
    exact h2.trans (mul_le_mul_of_nonneg_right (hcol_l2 k F hFA) (Real.sqrt_nonneg _))
  have hkhin_k : ∀ k ∈ K,
      Real.sqrt (∑ n ∈ F, ‖a n * ee k (T (z n))‖ ^ 2) ≤
        Real.sqrt 3 * (((2 : ℝ) ^ Fintype.card F)⁻¹ *
          ∑ ε : F → Bool, ‖∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1)))‖) :=
    fun k _ ↦ by
      rw [← Finset.sum_attach F]
      exact khintchine_deg1_l1 (fun n : F ↦ a n.1 * ee k (T (z n.1)))
  have hsum_k : ∑ k ∈ K, ∑ n ∈ F, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖ ≤
      Cs * Real.sqrt 3 * (C_l1 * Ke * CT * Kz * ‖f‖) := by
    have hstep1 : ∑ k ∈ K, ∑ n ∈ F, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖ ≤
        Cs * Real.sqrt 3 * (((2 : ℝ) ^ Fintype.card F)⁻¹ *
          ∑ ε : F → Bool, ∑ k ∈ K,
            ‖∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1)))‖) := by
      calc
        ∑ k ∈ K, ∑ n ∈ F, ‖ez n (S (e k))‖ * ‖a n * ee k (T (z n))‖
            ≤ ∑ k ∈ K, Cs * Real.sqrt (∑ n ∈ F, ‖a n * ee k (T (z n))‖ ^ 2) :=
              Finset.sum_le_sum hcs_k
        _ ≤ ∑ k ∈ K, Cs * (Real.sqrt 3 * (((2 : ℝ) ^ Fintype.card F)⁻¹ *
              ∑ ε : F → Bool,
                ‖∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1)))‖)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hkhin_k k hk) hCs_pos.le
        _ = Cs * Real.sqrt 3 * (((2 : ℝ) ^ Fintype.card F)⁻¹ *
              ∑ ε : F → Bool, ∑ k ∈ K,
                ‖∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1)))‖) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; ring
    refine hstep1.trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCs_pos.le (Real.sqrt_nonneg _)))
    have hper_eps : ∀ ε : F → Bool,
        ∑ k ∈ K, ‖∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1)))‖ ≤
          C_l1 * Ke * CT * Kz * ‖f‖ := fun ε ↦ by
      let β : ℕ → 𝕜 := fun n ↦ if h : n ∈ F then (radSign (ε ⟨n, h⟩) : 𝕜) else 0
      have hβ : ∀ n ∈ F, ‖β n‖ ≤ 1 := fun n hn ↦ by simp [β, hn]
      let fε : Z := ∑ n ∈ F, (β n * ez n f) • z n
      have hfε_bd : ‖fε‖ ≤ Kz * ‖f‖ := hKz f F β hβ
      have heq_k : ∀ k ∈ K,
          ee k (T fε) =
            ∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1))) := fun k _ ↦ by
        dsimp only [fε]
        rw [map_sum, map_sum, ← Finset.sum_attach F]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, hz_ub.eval_sum, ite_eq_left n.2]
        simp only [β, n.2, ↓reduceDIte]
        ring
      calc
        ∑ k ∈ K, ‖∑ n : F, (radSign (ε n) : 𝕜) * (a n.1 * ee k (T (z n.1)))‖
            = ∑ k ∈ K, ‖ee k (T fε)‖ := Finset.sum_congr rfl fun k hk ↦ by rw [heq_k k hk]
        _ ≤ C_l1 * Ke * ‖T fε‖ := hX_l1 K (T fε)
        _ ≤ C_l1 * Ke * (CT * ‖fε‖) :=
            mul_le_mul_of_nonneg_left (hCT fε) (mul_nonneg hC_l1_pos.le hKe_pos.le)
        _ ≤ C_l1 * Ke * (CT * (Kz * ‖f‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfε_bd hCT_pos.le)
              (mul_nonneg hC_l1_pos.le hKe_pos.le)
        _ = C_l1 * Ke * CT * Kz * ‖f‖ := by ring
    calc
      ((2 : ℝ) ^ Fintype.card F)⁻¹ * ∑ ε : F → Bool, _
          ≤ ((2 : ℝ) ^ Fintype.card F)⁻¹ * ∑ _ε : F → Bool, (C_l1 * Ke * CT * Kz * ‖f‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hper_eps ε) (by positivity)
      _ = C_l1 * Ke * CT * Kz * ‖f‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  have hcomb : (c₀ / 2) * ∑ n ∈ F, ‖a n‖ ≤ Cs * Real.sqrt 3 * (C_l1 * Ke * CT * Kz * ‖f‖) :=
    hlhs.trans hsum_k
  have hrew : (∑ n ∈ F, ‖a n‖) * (c₀ / 2) ≤ Cs * Real.sqrt 3 * (C_l1 * Ke * CT * Kz * ‖f‖) := by
    linarith
  have hfinal := (le_div_iff₀ (half_pos hc₀)).mpr hrew
  calc
    ∑ n ∈ F, ‖a n‖ ≤ (Cs * Real.sqrt 3 * (C_l1 * Ke * CT * Kz * ‖f‖)) / (c₀ / 2) := hfinal
    _ = 2 * Cs * Real.sqrt 3 * C_l1 * Ke * CT * Kz / c₀ * ‖f‖ := by ring

end DiagonalL1Envelope

end PolydiscHardyCombinatorics
